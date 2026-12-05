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
# Merged incoming-weight quadrant 00 for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `mergedSub00_0`. -/
def mergedSub00_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 30720406704463822) (.leaf
  14120147362216)) (.node (.leaf 23021766763822) (.empty))) (.node (.node (.leaf 12627258995990)
  (.empty)) (.node (.leaf 9670380886251) (.empty)))) (.node (.node (.node (.leaf 44909849401461)
  (.leaf 114600386966196)) (.node (.leaf 39766678500400) (.empty))) (.node (.node (.leaf
  44807762486943) (.empty)) (.node (.leaf 829268533473808) (.empty))))) (.node (.node (.node
  (.node (.leaf 239241972302188) (.leaf 73246648712548)) (.node (.leaf 106383523505193) (.empty)))
  (.node (.node (.leaf 256773900136594) (.empty)) (.node (.leaf 96435261315730) (.empty)))) (.node
  (.node (.node (.leaf 81558865433624) (.leaf 964295141106040)) (.node (.leaf 17566201369187)
  (.empty))) (.node (.node (.leaf 73736610599510) (.empty)) (.node (.leaf 228737987184082)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 366338159221556) (.leaf 31565234452787))
  (.node (.leaf 77346307705544) (.empty))) (.node (.node (.leaf 279037123187162) (.empty)) (.node
  (.leaf 67932363065933) (.empty)))) (.node (.node (.node (.leaf 8890294307287) (.leaf
  420130367907465)) (.node (.leaf 36408385373468) (.empty))) (.node (.node (.leaf 74179676125689)
  (.empty)) (.node (.leaf 264609764731905) (.empty))))) (.node (.node (.node (.node (.leaf
  148239746882325) (.leaf 61754117928688)) (.node (.leaf 64914976518577) (.empty))) (.node (.node
  (.leaf 33985089059687) (.empty)) (.node (.leaf 596054404487584) (.empty)))) (.node (.node (.node
  (.leaf 27593045437474) (.empty)) (.node (.leaf 60122351318674) (.empty))) (.node (.node (.leaf
  12340257050070) (.empty)) (.node (.leaf 134345674593876) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 62756735426416) (.leaf 23279638892134)) (.node (.leaf
  39321431732191) (.empty))) (.node (.node (.leaf 114469279827793) (.empty)) (.node (.leaf
  33015026007967) (.empty)))) (.node (.node (.node (.leaf 52980528672530) (.leaf 62838369087392))
  (.node (.leaf 9880451004339) (.empty))) (.node (.node (.leaf 400352998718041) (.empty)) (.node
  (.leaf 335331864836235) (.empty))))) (.node (.node (.node (.node (.leaf 20944719669153) (.leaf
  232597786028493)) (.node (.leaf 45509201890908) (.empty))) (.node (.node (.leaf 19490948187145)
  (.empty)) (.node (.leaf 50918428421916) (.empty)))) (.node (.node (.node (.leaf 34972033900429)
  (.empty)) (.node (.leaf 35218283525179) (.empty))) (.node (.node (.leaf 79012053302478)
  (.empty)) (.node (.leaf 19991696620870) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  36546537661441) (.leaf 55663014208595)) (.node (.leaf 17032988819643) (.empty))) (.node (.node
  (.leaf 226674033907125) (.empty)) (.node (.leaf 78098873972841) (.empty)))) (.node (.node (.node
  (.leaf 36529012459457) (.leaf 473784415719570)) (.node (.leaf 103016190068072) (.empty))) (.node
  (.node (.leaf 197498231455790) (.empty)) (.node (.leaf 75612561212466) (.empty))))) (.node
  (.node (.node (.node (.leaf 19765788951684) (.leaf 159408958824492)) (.node (.leaf
  16726873253736) (.empty))) (.node (.node (.leaf 192459943039375) (.empty)) (.node (.leaf
  81338894683867) (.empty)))) (.node (.node (.node (.leaf 14861355397346) (.empty)) (.node (.leaf
  32139430274091) (.empty))) (.node (.node (.leaf 213451326810766) (.empty)) (.node (.leaf
  35548741147085) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  96372621697130) (.leaf 40160666900493)) (.node (.leaf 26798666755300) (.empty))) (.node (.node
  (.leaf 82208829253422) (.empty)) (.node (.leaf 104353110147526) (.empty)))) (.node (.node (.node
  (.leaf 193102671114510) (.leaf 21719173512475)) (.node (.leaf 215480542066841) (.empty))) (.node
  (.node (.leaf 65534134286125) (.empty)) (.node (.leaf 33543163350904) (.empty))))) (.node (.node
  (.node (.node (.leaf 47398432602172) (.leaf 279631893746929)) (.node (.leaf 12499703831087)
  (.empty))) (.node (.node (.leaf 16807093271620) (.empty)) (.node (.leaf 93301269168061)
  (.empty)))) (.node (.node (.node (.leaf 7901355850358) (.leaf 573865994200699)) (.node (.leaf
  56088948548633) (.empty))) (.node (.node (.leaf 136164344301812) (.empty)) (.node (.leaf
  223341136115946) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42076701816962) (.leaf
  50775478234790)) (.node (.leaf 28667145736023) (.empty))) (.node (.node (.leaf 30451394747428)
  (.empty)) (.node (.leaf 32712277765746) (.empty)))) (.node (.node (.node (.leaf 22566733507596)
  (.leaf 89990853182190)) (.node (.leaf 301290104558095) (.empty))) (.node (.node (.leaf
  425651367657464) (.empty)) (.node (.leaf 66847545049357) (.empty))))) (.node (.node (.node
  (.node (.leaf 41903121974697) (.leaf 95907389377633)) (.node (.leaf 16647826433061) (.empty)))
  (.node (.node (.leaf 37277276452236) (.empty)) (.node (.leaf 26204979251588) (.empty)))) (.node
  (.node (.node (.leaf 26958844517842) (.empty)) (.node (.leaf 82806514232577) (.empty))) (.node
  (.node (.leaf 21841197653591) (.empty)) (.node (.leaf 204286417357348) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 46740585642638) (.leaf 394200870796512)) (.node (.leaf
  136669588375396) (.empty))) (.node (.node (.leaf 230659435900721) (.empty)) (.node (.leaf
  148600150728862) (.empty)))) (.node (.node (.node (.leaf 81940576485693) (.leaf 59214496219271))
  (.node (.leaf 8578063638768) (.empty))) (.node (.node (.leaf 258605465948892) (.empty)) (.node
  (.leaf 49009006497246) (.empty))))) (.node (.node (.node (.node (.leaf 112126584656480) (.leaf
  322916377483796)) (.node (.leaf 5949789526200) (.empty))) (.node (.node (.leaf 54896783128162)
  (.empty)) (.node (.leaf 106043754248789) (.empty)))) (.node (.node (.node (.leaf 74564088015035)
  (.empty)) (.node (.leaf 72546139452441) (.empty))) (.node (.node (.leaf 27949060361295)
  (.empty)) (.node (.leaf 20943474162435) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  50835821198071) (.leaf 104638148660305)) (.node (.leaf 77784410566237) (.empty))) (.node (.node
  (.leaf 30305011945111) (.empty)) (.node (.leaf 383016913335017) (.empty)))) (.node (.node (.node
  (.leaf 46191089242175) (.leaf 116921458481702)) (.node (.leaf 35678649980330) (.empty))) (.node
  (.node (.leaf 195903111240924) (.empty)) (.node (.leaf 363934799018335) (.empty))))) (.node
  (.node (.node (.node (.leaf 18370895331317) (.leaf 1366565319506391)) (.node (.leaf
  10522605370606) (.empty))) (.node (.node (.leaf 66588222043279) (.empty)) (.node (.leaf
  26677074285267) (.empty)))) (.node (.node (.node (.leaf 179728905587598) (.empty)) (.node (.leaf
  26777476760825) (.empty))) (.node (.node (.leaf 62050002787798) (.empty)) (.node (.leaf
  41472231034475) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  141642277085784) (.leaf 29485186220752)) (.node (.leaf 163506219682704) (.empty))) (.node (.node
  (.leaf 19086501344172) (.empty)) (.node (.leaf 22639658527238) (.empty)))) (.node (.node (.node
  (.leaf 166460091778500) (.leaf 57536851221259)) (.node (.leaf 28186943004503) (.empty))) (.node
  (.node (.leaf 211856956034943) (.empty)) (.node (.leaf 50539581391424) (.empty))))) (.node
  (.node (.node (.node (.leaf 44671940856712) (.leaf 103444968197575)) (.node (.leaf
  12744666322865) (.empty))) (.node (.node (.leaf 268132650816823) (.empty)) (.node (.leaf
  49824419978411) (.empty)))) (.node (.node (.node (.leaf 20653790554070) (.leaf
  11229347527666085)) (.node (.leaf 13243351052548) (.empty))) (.node (.node (.leaf
  144397152372195) (.empty)) (.node (.leaf 73580353889346) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 56282274644733) (.leaf 44204715403266)) (.node (.leaf 106965271075704)
  (.empty))) (.node (.node (.leaf 52241862957225) (.empty)) (.node (.leaf 36686816361308)
  (.empty)))) (.node (.node (.node (.leaf 13250300689638) (.leaf 1337330008086458)) (.node (.leaf
  37158263977891) (.empty))) (.node (.node (.leaf 342493565254636) (.empty)) (.node (.leaf
  75458580346244) (.empty))))) (.node (.node (.node (.node (.leaf 54718573794854) (.leaf
  657385716870169)) (.node (.leaf 29314853400826) (.empty))) (.node (.node (.leaf 85993507134697)
  (.empty)) (.node (.leaf 28819708555081) (.empty)))) (.node (.node (.node (.leaf 54822167144910)
  (.empty)) (.node (.leaf 14879745124431) (.empty))) (.node (.node (.leaf 17040904025952)
  (.empty)) (.node (.leaf 39695214250027) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 110186985664725) (.leaf 79976945474442)) (.node (.leaf 191796452526145) (.empty))) (.node
  (.node (.leaf 106636241862434) (.empty)) (.node (.leaf 207040846113193) (.empty)))) (.node
  (.node (.node (.leaf 49421896466462) (.leaf 29002995435024)) (.node (.leaf 6565927479780)
  (.empty))) (.node (.node (.leaf 77867518401791) (.empty)) (.node (.leaf 80578554681693)
  (.empty))))) (.node (.node (.node (.node (.leaf 80123177578206) (.leaf 159012193521262)) (.node
  (.leaf 22494309349947) (.empty))) (.node (.node (.leaf 14003437967322) (.empty)) (.node (.leaf
  141298774125570) (.empty)))) (.node (.node (.node (.leaf 76289799246994) (.empty)) (.node (.leaf
  88251859329707) (.empty))) (.node (.node (.leaf 30561182724488) (.empty)) (.node (.leaf
  20877261564403) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 15136493344517) (.leaf
  33007581337546)) (.node (.leaf 11181044396997) (.empty))) (.node (.node (.leaf 32103006896333)
  (.empty)) (.node (.leaf 16199320199200196) (.empty)))) (.node (.node (.node (.leaf
  50803296617967) (.leaf 203810431295178)) (.node (.leaf 29073268413266) (.empty))) (.node (.node
  (.leaf 39163007163685) (.empty)) (.node (.leaf 82561104030870) (.empty))))) (.node (.node (.node
  (.node (.leaf 26420661959386) (.leaf 247619280019441)) (.node (.leaf 67972507381743) (.empty)))
  (.node (.node (.leaf 85679104613725) (.empty)) (.node (.leaf 47756127905513) (.empty)))) (.node
  (.node (.node (.leaf 120621753527304) (.empty)) (.node (.leaf 173081983216228) (.empty))) (.node
  (.node (.leaf 200962792832217) (.empty)) (.node (.leaf 41124989291526) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 58091950601947) (.leaf 97455805661676)) (.node
  (.leaf 24690962332522) (.empty))) (.node (.node (.leaf 31402538458751) (.empty)) (.node (.leaf
  25896564370613) (.empty)))) (.node (.node (.node (.leaf 425728125037850) (.leaf
  132104655916077)) (.node (.leaf 17249136208332) (.empty))) (.node (.node (.leaf 532602921930181)
  (.empty)) (.node (.leaf 67412222382820) (.empty))))) (.node (.node (.node (.node (.leaf
  119431482808293) (.leaf 117318462977750)) (.node (.leaf 22753685738200) (.empty))) (.node (.node
  (.leaf 26070670594816) (.empty)) (.node (.leaf 40637531827878) (.empty)))) (.node (.node (.node
  (.leaf 19895290881062) (.leaf 721873254429917)) (.node (.leaf 25966804684319) (.empty))) (.node
  (.node (.leaf 34595226903333) (.empty)) (.node (.leaf 980013795429400) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 181862171183325) (.leaf 55980770446415)) (.node (.leaf
  75046011449465) (.empty))) (.node (.node (.leaf 33473022261890) (.empty)) (.node (.leaf
  58360508681127) (.empty)))) (.node (.node (.node (.leaf 276794976222139) (.leaf
  381162240397710)) (.node (.leaf 127451962925262) (.empty))) (.node (.node (.leaf 61583893257389)
  (.empty)) (.node (.leaf 59856477001803) (.empty))))) (.node (.node (.node (.node (.leaf
  88202263266864) (.leaf 42007734905314)) (.node (.leaf 6498524187054) (.empty))) (.node (.node
  (.leaf 142208044916474) (.empty)) (.node (.leaf 31499509957092) (.empty)))) (.node (.node (.node
  (.leaf 14692585046111) (.empty)) (.node (.leaf 32769129199517) (.empty))) (.node (.node (.leaf
  13740127728068) (.empty)) (.node (.leaf 211972988802196) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 218120008058779) (.leaf 32487623544267)) (.node (.leaf
  168640103464455) (.empty))) (.node (.node (.leaf 200705828738970) (.empty)) (.node (.leaf
  29758330463132) (.empty)))) (.node (.node (.node (.leaf 11750155280256) (.leaf 181842979074034))
  (.node (.leaf 58848803553688) (.empty))) (.node (.node (.leaf 249112536480131) (.empty)) (.node
  (.leaf 33146831904005) (.empty))))) (.node (.node (.node (.node (.leaf 118077842548077) (.leaf
  154339652834804)) (.node (.leaf 60570960484565) (.empty))) (.node (.node (.leaf 31994513804083)
  (.empty)) (.node (.leaf 68447601374834) (.empty)))) (.node (.node (.node (.leaf 7171666103376)
  (.empty)) (.node (.leaf 84951223791179) (.empty))) (.node (.node (.leaf 49537582113456)
  (.empty)) (.node (.leaf 46676120426316) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  40250437992728) (.leaf 46533352519959)) (.node (.leaf 157644721232803) (.empty))) (.node (.node
  (.leaf 84167613553147) (.empty)) (.node (.leaf 131446193270635) (.empty)))) (.node (.node (.node
  (.leaf 12962006444886) (.leaf 103039517242581)) (.node (.leaf 12574227831265) (.empty))) (.node
  (.node (.leaf 51815075519704) (.empty)) (.node (.leaf 279605473134449) (.empty))))) (.node
  (.node (.node (.node (.leaf 55195807945061) (.leaf 130754555545532)) (.node (.leaf
  37213119724317) (.empty))) (.node (.node (.leaf 236999633754117) (.empty)) (.node (.leaf
  44045219697588) (.empty)))) (.node (.node (.node (.leaf 86870715384318) (.empty)) (.node (.leaf
  33233469053650) (.empty))) (.node (.node (.leaf 22891316522839) (.empty)) (.node (.leaf
  15629157945908) (.empty)))))))))

/-- Certificate definition `mergedSub00_1`. -/
def mergedSub00_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 264885953565009) (.leaf
  66043044702816)) (.node (.leaf 88631352226358) (.empty))) (.node (.node (.leaf 93414573393202)
  (.empty)) (.node (.leaf 67681858767124) (.empty)))) (.node (.node (.node (.leaf 36079495019657)
  (.leaf 357740866630382)) (.node (.leaf 16674425544042) (.empty))) (.node (.node (.leaf
  37988035668850) (.empty)) (.node (.leaf 25861649455338) (.empty))))) (.node (.node (.node (.node
  (.leaf 21255762674285) (.leaf 422583166187100)) (.node (.leaf 22929534632986) (.empty))) (.node
  (.node (.leaf 31587449717542) (.empty)) (.node (.leaf 153513433548840) (.empty)))) (.node (.node
  (.node (.leaf 82087324586390) (.leaf 439127872476134)) (.node (.leaf 9225202360371) (.empty)))
  (.node (.node (.leaf 128189186782359) (.empty)) (.node (.leaf 121103320178375) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 65031356569276) (.leaf 431801310897748)) (.node (.leaf
  202964825154180) (.empty))) (.node (.node (.leaf 74074816294855) (.empty)) (.node (.leaf
  41919949109960) (.empty)))) (.node (.node (.node (.leaf 164617994498556) (.leaf
  248720051013075)) (.node (.leaf 13119548618709) (.empty))) (.node (.node (.leaf 69709869415261)
  (.empty)) (.node (.leaf 30888324173406) (.empty))))) (.node (.node (.node (.node (.leaf
  46475605564163) (.leaf 70594795144156)) (.node (.leaf 37809283835610) (.empty))) (.node (.node
  (.leaf 47777594496367) (.empty)) (.node (.leaf 315873944216433) (.empty)))) (.node (.node (.node
  (.leaf 58697360309615) (.empty)) (.node (.leaf 91804107920465) (.empty))) (.node (.node (.leaf
  36936603807156) (.empty)) (.node (.leaf 38765342776851) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 69962072103531) (.leaf 29294469153403)) (.node (.leaf
  54665146128496) (.empty))) (.node (.node (.leaf 293299737164025) (.empty)) (.node (.leaf
  37309890397330) (.empty)))) (.node (.node (.node (.leaf 18326184490590) (.leaf 84946321558555))
  (.node (.leaf 121122601132524) (.empty))) (.node (.node (.leaf 75573830146849) (.empty)) (.node
  (.leaf 149292678259796) (.empty))))) (.node (.node (.node (.node (.leaf 122956055516369) (.leaf
  55201579426875)) (.node (.leaf 48789173636393) (.empty))) (.node (.node (.leaf 42489172053406)
  (.empty)) (.node (.leaf 123356345416911) (.empty)))) (.node (.node (.node (.leaf 44314236130832)
  (.empty)) (.node (.leaf 29884764396090) (.empty))) (.node (.node (.leaf 43317608249782)
  (.empty)) (.node (.leaf 16795748908819) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  106284590539209) (.leaf 34858139299180)) (.node (.leaf 82253449045593) (.empty))) (.node (.node
  (.leaf 119577067284845) (.empty)) (.node (.leaf 149217297024465) (.empty)))) (.node (.node
  (.node (.leaf 21343082186921) (.leaf 208159475969940)) (.node (.leaf 23813511170654) (.empty)))
  (.node (.node (.leaf 34259946815145) (.empty)) (.node (.leaf 133614919756107) (.empty)))))
  (.node (.node (.node (.node (.leaf 13663933712172) (.leaf 294509671368613)) (.node (.leaf
  66189124064305) (.empty))) (.node (.node (.leaf 161035920528519) (.empty)) (.node (.leaf
  95055447357403) (.empty)))) (.node (.node (.node (.leaf 26543918045804) (.empty)) (.node (.leaf
  14884792723711) (.empty))) (.node (.node (.leaf 25026150865847) (.empty)) (.node (.leaf
  26445374621748) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  1369190499420633) (.leaf 37532653405797)) (.node (.leaf 30035916259319) (.empty))) (.node (.node
  (.leaf 57988826648416) (.empty)) (.node (.leaf 73507767938341) (.empty)))) (.node (.node (.node
  (.leaf 141451648721921) (.leaf 116689027223661)) (.node (.leaf 12901398523010) (.empty))) (.node
  (.node (.leaf 120745287538830) (.empty)) (.node (.leaf 67071193124174) (.empty))))) (.node
  (.node (.node (.node (.leaf 19767409596211) (.leaf 441871879139276)) (.node (.leaf
  17675749313433) (.empty))) (.node (.node (.leaf 21266097780838) (.empty)) (.node (.leaf
  164326756011851) (.empty)))) (.node (.node (.node (.leaf 20828896983460) (.leaf
  730554309863653)) (.node (.leaf 40713046787941) (.empty))) (.node (.node (.leaf 39204595572200)
  (.empty)) (.node (.leaf 60888232929767) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  128748230211873) (.leaf 32086778327122)) (.node (.leaf 53045837869584) (.empty))) (.node (.node
  (.leaf 37787190517532) (.empty)) (.node (.leaf 885118284010701) (.empty)))) (.node (.node (.node
  (.leaf 16828920676999) (.leaf 113505585068534)) (.node (.leaf 97098801756554) (.empty))) (.node
  (.node (.leaf 116108192374786) (.empty)) (.node (.leaf 48706661953972) (.empty))))) (.node
  (.node (.node (.node (.leaf 66444808320258) (.leaf 176102291262320)) (.node (.leaf
  17244321109898) (.empty))) (.node (.node (.leaf 41488839252891) (.empty)) (.node (.leaf
  131292825341137) (.empty)))) (.node (.node (.node (.leaf 20897317308277) (.empty)) (.node (.leaf
  13857076888027) (.empty))) (.node (.node (.leaf 17712004975774) (.empty)) (.node (.leaf
  398250103073901) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 28857664033333)
  (.leaf 25045957709253)) (.node (.leaf 30605266335677) (.empty))) (.node (.node (.leaf
  40609717584737) (.empty)) (.node (.leaf 18607017748951) (.empty)))) (.node (.node (.node (.leaf
  26483451073035) (.leaf 60514942743411)) (.node (.leaf 19253605284629) (.empty))) (.node (.empty)
  (.node (.leaf 69589092807492) (.empty))))) (.node (.node (.node (.node (.leaf 263694629220288)
  (.leaf 182222617058625)) (.node (.leaf 16143192732841) (.empty))) (.node (.node (.leaf
  20833174922802) (.empty)) (.node (.leaf 43245351545178) (.empty)))) (.node (.node (.node (.leaf
  19694008890037) (.empty)) (.node (.leaf 201317875828563) (.empty))) (.node (.node (.leaf
  18267177329835) (.empty)) (.node (.leaf 129749363684241) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 20566529869864) (.leaf 58430893566272)) (.node (.leaf 45638861610830)
  (.empty))) (.node (.node (.leaf 191312170312383) (.empty)) (.node (.leaf 81497340826986)
  (.empty)))) (.node (.node (.node (.leaf 33831222954284) (.leaf 299958355189060)) (.node (.leaf
  142851061445850) (.empty))) (.node (.node (.leaf 443787140884680) (.empty)) (.node (.leaf
  257569279025525) (.empty))))) (.node (.node (.node (.node (.leaf 234025650277486) (.leaf
  34772557701928)) (.node (.leaf 27134754769157) (.empty))) (.node (.node (.leaf 576248675876774)
  (.empty)) (.node (.leaf 32179402044761) (.empty)))) (.node (.node (.node (.leaf 51166495313164)
  (.empty)) (.node (.leaf 13499703998278) (.empty))) (.node (.node (.leaf 135315698548440)
  (.empty)) (.node (.leaf 73818410144564) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.leaf 84231679954801) (.leaf 21844509097831)) (.node (.leaf
  126322961488056) (.empty))) (.node (.node (.leaf 61455609461355) (.empty)) (.node (.leaf
  187385908243548) (.empty)))) (.node (.node (.node (.leaf 41880429531166) (.leaf 48568704374705))
  (.node (.leaf 9136788901895) (.empty))) (.node (.node (.leaf 35718208853686) (.empty)) (.node
  (.leaf 37133779289906) (.empty))))) (.node (.node (.node (.node (.leaf 73550806796658) (.leaf
  1101242015591890)) (.node (.leaf 43165856098732) (.empty))) (.node (.node (.leaf 17245298189177)
  (.empty)) (.node (.leaf 82138853181723) (.empty)))) (.node (.node (.node (.leaf 23056785969678)
  (.leaf 349497846780322)) (.node (.leaf 18702908306636) (.empty))) (.node (.node (.leaf
  200440563548306) (.empty)) (.node (.leaf 53238121601663) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 23709596636814) (.leaf 105282866782694)) (.node (.leaf 342317458460148)
  (.empty))) (.node (.node (.leaf 59476239355297) (.empty)) (.node (.leaf 172234316963796)
  (.empty)))) (.node (.node (.node (.leaf 19164706813825) (.leaf 278318060033831)) (.node (.leaf
  40935336044182) (.empty))) (.node (.node (.leaf 122991936191200) (.empty)) (.node (.leaf
  48514533774984) (.empty))))) (.node (.node (.node (.node (.leaf 52818194981864) (.leaf
  174742395064380)) (.node (.leaf 14177825314138) (.empty))) (.node (.node (.leaf 24373090879264)
  (.empty)) (.node (.leaf 45599393763184) (.empty)))) (.node (.node (.node (.leaf 25171232243988)
  (.empty)) (.node (.leaf 11241882019300) (.empty))) (.node (.node (.leaf 651765274067215)
  (.empty)) (.node (.leaf 34608800713085) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 56393962492052) (.leaf 29228354204458)) (.node (.leaf 32924985867372) (.empty))) (.node
  (.node (.leaf 189120943079112) (.empty)) (.node (.leaf 209496296384780) (.empty)))) (.node
  (.node (.node (.leaf 43815934756842) (.leaf 102308029457962)) (.node (.leaf 17846898921958)
  (.empty))) (.node (.node (.leaf 503945867305522) (.empty)) (.node (.leaf 337785019697980)
  (.empty))))) (.node (.node (.node (.node (.leaf 334731066239736) (.leaf 106290791028157)) (.node
  (.leaf 8134373689254) (.empty))) (.node (.node (.leaf 28044081426021) (.empty)) (.node (.leaf
  115198503043786) (.empty)))) (.node (.node (.node (.leaf 13991790517604) (.empty)) (.node (.leaf
  34084187747230) (.empty))) (.node (.node (.leaf 15964934096648) (.empty)) (.node (.leaf
  404665356933501) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 87646556362108) (.leaf
  52092705546178)) (.node (.leaf 12605240888982) (.empty))) (.node (.node (.leaf 36655076087321)
  (.empty)) (.node (.leaf 175994301310545) (.empty)))) (.node (.node (.node (.leaf
  217176283608523) (.leaf 178087163601626)) (.node (.leaf 105495873740377) (.empty))) (.node
  (.node (.leaf 25380646595079) (.empty)) (.node (.leaf 253062067224656) (.empty))))) (.node
  (.node (.node (.node (.leaf 87840099371103) (.leaf 127415753498380)) (.node (.leaf
  67031869293700) (.empty))) (.node (.node (.leaf 117238955521770) (.empty)) (.node (.leaf
  50043328797818) (.empty)))) (.node (.node (.node (.leaf 59168620247963) (.empty)) (.node (.leaf
  36077600132680) (.empty))) (.node (.node (.leaf 62011680722866) (.empty)) (.node (.leaf
  34696429467527) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  311491441843922) (.leaf 19654804929749)) (.node (.leaf 47289981998283) (.empty))) (.node (.node
  (.leaf 369193332594328) (.empty)) (.node (.leaf 14471932811676) (.empty)))) (.node (.node (.node
  (.leaf 58964842797933) (.leaf 207888106536774)) (.node (.leaf 14373307129946) (.empty))) (.node
  (.node (.leaf 138737637780178) (.empty)) (.node (.leaf 163012911614184) (.empty))))) (.node
  (.node (.node (.node (.leaf 15932959388758) (.leaf 105042015253108)) (.node (.leaf
  21101562507302) (.empty))) (.node (.node (.leaf 755366405444167) (.empty)) (.node (.leaf
  52976965147694) (.empty)))) (.node (.node (.node (.leaf 16966632144225) (.leaf
  23676778179302792)) (.node (.leaf 32460982757828) (.empty))) (.node (.node (.leaf
  22474794509649) (.empty)) (.node (.leaf 29027371436094) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 305525858668769) (.leaf 41011800669115)) (.node (.leaf 55332778767490)
  (.empty))) (.node (.node (.leaf 155893684593369) (.empty)) (.node (.leaf 48549006997972)
  (.empty)))) (.node (.node (.node (.leaf 11966098672271) (.leaf 583372767313167)) (.node (.leaf
  27355901844508) (.empty))) (.node (.node (.leaf 32687236768092) (.empty)) (.node (.leaf
  345051850717978) (.empty))))) (.node (.node (.node (.node (.leaf 28854218419053) (.leaf
  2102282157043512)) (.node (.leaf 18801309973828) (.empty))) (.node (.node (.leaf
  268219272645103) (.empty)) (.node (.leaf 47287453858582) (.empty)))) (.node (.node (.node (.leaf
  50281803167312) (.empty)) (.node (.leaf 53847179970044) (.empty))) (.node (.node (.leaf
  13985295583274) (.empty)) (.node (.leaf 37262767319457) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 304558398076501) (.leaf 48751339353897)) (.node (.leaf
  127547316916720) (.empty))) (.node (.node (.leaf 45651621920384) (.empty)) (.node (.leaf
  36446358659887) (.empty)))) (.node (.node (.node (.leaf 24238064450224) (.leaf 145210315264230))
  (.node (.leaf 32148922426302) (.empty))) (.node (.node (.leaf 461873421073601) (.empty)) (.node
  (.leaf 272977363277846) (.empty))))) (.node (.node (.node (.node (.leaf 54422769883612) (.leaf
  29344708189779)) (.node (.leaf 11394797204907) (.empty))) (.node (.node (.leaf 17956836275453)
  (.empty)) (.node (.leaf 60754951085321) (.empty)))) (.node (.node (.node (.leaf 9769255756366)
  (.empty)) (.node (.leaf 241917521759832) (.empty))) (.node (.node (.leaf 24996123117533)
  (.empty)) (.node (.leaf 56140577757230) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  51648261572153) (.leaf 39501754398375)) (.node (.leaf 52426169107800) (.empty))) (.node (.node
  (.leaf 83651292033964) (.empty)) (.node (.leaf 190441417965132) (.empty)))) (.node (.node (.node
  (.leaf 80766775236160) (.leaf 165465635969327)) (.node (.leaf 59500417832985) (.empty))) (.node
  (.node (.leaf 100431557331802) (.empty)) (.node (.leaf 544202469782434) (.empty))))) (.node
  (.node (.node (.node (.leaf 171943623464557) (.leaf 62728951155218)) (.node (.leaf
  173974331658021) (.empty))) (.node (.node (.leaf 29760794966672) (.empty)) (.node (.leaf
  24344206866768) (.empty)))) (.node (.node (.node (.leaf 14301179164311) (.empty)) (.node (.leaf
  56148760755684) (.empty))) (.node (.node (.leaf 27125890750697) (.empty)) (.node (.leaf
  41219181367657) (.empty)))))))))

/-- Certificate definition `mergedSub00_2`. -/
def mergedSub00_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1512864947290863) (.leaf
  20152742350523)) (.node (.leaf 136417138317812) (.empty))) (.node (.node (.leaf 55591626309439)
  (.empty)) (.node (.leaf 22344119202922) (.empty)))) (.node (.node (.node (.leaf 34949950178461)
  (.leaf 248049947981117)) (.node (.leaf 30702979351602) (.empty))) (.node (.node (.leaf
  115444705371030) (.empty)) (.node (.leaf 25969997511676) (.empty))))) (.node (.node (.node
  (.node (.leaf 16495668019373) (.leaf 82885511116306)) (.node (.leaf 721944979022124) (.empty)))
  (.node (.node (.leaf 34080784171862) (.empty)) (.node (.leaf 85741571965509) (.empty)))) (.node
  (.node (.node (.leaf 15399123799833) (.leaf 375083952079732)) (.node (.leaf 11833641965630)
  (.empty))) (.node (.node (.leaf 63210157607095) (.empty)) (.node (.leaf 189655753859156)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 38172309454014) (.leaf 16338882257544))
  (.node (.leaf 565201815398221) (.empty))) (.node (.node (.leaf 178873197269801) (.empty)) (.node
  (.leaf 63351016178189) (.empty)))) (.node (.node (.node (.leaf 16222985929834) (.leaf
  894601908980689)) (.node (.leaf 25798241759911) (.empty))) (.node (.node (.leaf 50771324701178)
  (.empty)) (.node (.leaf 26259749690461) (.empty))))) (.node (.node (.node (.node (.leaf
  30380196524109) (.leaf 93604667357265)) (.node (.leaf 27011459358649) (.empty))) (.node (.node
  (.leaf 29569027313220) (.empty)) (.node (.leaf 145768902720652) (.empty)))) (.node (.node (.node
  (.leaf 29152193074930) (.empty)) (.node (.leaf 19116549614668) (.empty))) (.node (.node (.leaf
  39357985383618) (.empty)) (.node (.leaf 72122660295545) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 54221516598415) (.leaf 17152962787032)) (.node (.leaf
  25645789061275) (.empty))) (.node (.node (.leaf 551987307073808) (.empty)) (.node (.leaf
  64968259604132) (.empty)))) (.node (.node (.node (.leaf 118961401442715) (.leaf
  152197498909746)) (.node (.leaf 22851739197438) (.empty))) (.node (.node (.leaf 244288267898471)
  (.empty)) (.node (.leaf 144322232708618) (.empty))))) (.node (.node (.node (.node (.leaf
  506740995214758) (.leaf 84851633843690)) (.node (.leaf 19179980502749) (.empty))) (.node (.node
  (.leaf 25255742909173) (.empty)) (.node (.leaf 41804079659290) (.empty)))) (.node (.node (.node
  (.leaf 22692024570455) (.empty)) (.node (.leaf 29086533232062) (.empty))) (.node (.node (.leaf
  23176686621841) (.empty)) (.node (.leaf 316534257637529) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 73122812172706) (.leaf 83916500060133)) (.node (.leaf 19034714338449)
  (.empty))) (.node (.node (.leaf 103751843123007) (.empty)) (.node (.leaf 312587943765369)
  (.empty)))) (.node (.node (.node (.leaf 50442746354329) (.leaf 383435949411929)) (.node (.leaf
  39757415313812) (.empty))) (.node (.node (.leaf 91499552772811) (.empty)) (.node (.leaf
  654768190908479) (.empty))))) (.node (.node (.node (.node (.leaf 68245620434536) (.leaf
  148433270188629)) (.node (.leaf 6747785202706) (.empty))) (.node (.node (.leaf 295157063767164)
  (.empty)) (.node (.leaf 169597897440000) (.empty)))) (.node (.node (.node (.leaf 14380392469667)
  (.empty)) (.node (.leaf 16398074600716) (.empty))) (.node (.node (.leaf 30020985394713)
  (.empty)) (.node (.leaf 88468417342870) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 387481558319129) (.leaf 96297123475988)) (.node (.leaf 37340557704365)
  (.empty))) (.node (.node (.leaf 34657207541350) (.empty)) (.node (.leaf 26252860705954)
  (.empty)))) (.node (.node (.node (.leaf 500327095295818) (.leaf 253844508652652)) (.node (.leaf
  29938071348462) (.empty))) (.node (.node (.leaf 51784135892272) (.empty)) (.node (.leaf
  52396195448434) (.empty))))) (.node (.node (.node (.node (.leaf 27370009196401) (.leaf
  298324134593198)) (.node (.leaf 13360276828121) (.empty))) (.node (.node (.leaf 393278185138528)
  (.empty)) (.node (.leaf 52148749935907) (.empty)))) (.node (.node (.node (.leaf 9103807632640)
  (.leaf 2729863966119460)) (.node (.leaf 17054514554098) (.empty))) (.node (.node (.leaf
  37200420481788) (.empty)) (.node (.leaf 62204624489298) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 196076117896357) (.leaf 23454714978638)) (.node (.leaf 27541504280013)
  (.empty))) (.node (.node (.leaf 112068718148086) (.empty)) (.node (.leaf 47279389937171)
  (.empty)))) (.node (.node (.node (.leaf 19368527847444) (.leaf 492043016277981)) (.node (.leaf
  23907626408268) (.empty))) (.node (.node (.leaf 588929928539385) (.empty)) (.node (.leaf
  80514682272008) (.empty))))) (.node (.node (.node (.node (.leaf 83073288809777) (.leaf
  281417978452699)) (.node (.leaf 34954794067744) (.empty))) (.node (.node (.leaf 165980760409494)
  (.empty)) (.node (.leaf 59619561604416) (.empty)))) (.node (.node (.node (.leaf 25330219223865)
  (.empty)) (.node (.leaf 15360950999390) (.empty))) (.node (.node (.leaf 36002985095989)
  (.empty)) (.node (.leaf 127722962677134) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 39837953491811) (.leaf 209227871713150)) (.node (.leaf 65580461650886) (.empty)))
  (.node (.node (.leaf 57327204913877) (.empty)) (.node (.leaf 268255359633355) (.empty)))) (.node
  (.node (.node (.leaf 49593686205639) (.leaf 87198158903767)) (.node (.leaf 16944700864264)
  (.empty))) (.node (.node (.leaf 651869132909321) (.empty)) (.node (.leaf 131244388501975)
  (.empty))))) (.node (.node (.node (.node (.leaf 44733523202958) (.leaf 55063216011766)) (.node
  (.leaf 9637895152740) (.empty))) (.node (.node (.leaf 24642575206210) (.empty)) (.node (.leaf
  49366987430801) (.empty)))) (.node (.node (.node (.leaf 17409229647740) (.empty)) (.node (.leaf
  1980370097764711) (.empty))) (.node (.node (.leaf 19554834796214) (.empty)) (.node (.leaf
  24060781257835) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 31014965283997) (.leaf
  59534091489075)) (.node (.leaf 15024073742683) (.empty))) (.node (.node (.leaf 45364438001068)
  (.empty)) (.node (.leaf 366662814805499) (.empty)))) (.node (.node (.node (.leaf 61654909454456)
  (.leaf 75758943988947)) (.node (.leaf 70672769557683) (.empty))) (.node (.node (.leaf
  108167228783029) (.empty)) (.node (.leaf 337034174264923) (.empty))))) (.node (.node (.node
  (.node (.leaf 54454357180747) (.leaf 53903475259769)) (.node (.leaf 17256877467578) (.empty)))
  (.node (.node (.leaf 42532609418060) (.empty)) (.node (.leaf 16672848499078) (.empty)))) (.node
  (.node (.node (.leaf 11319123066322) (.empty)) (.node (.leaf 98142886224344) (.empty))) (.node
  (.node (.leaf 134472787898100) (.empty)) (.node (.leaf 86821684888783) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 1809370514756040) (.leaf
  21968027214101)) (.node (.leaf 42575917979531) (.empty))) (.node (.node (.leaf 28961238500482)
  (.empty)) (.node (.leaf 72059113608923) (.empty)))) (.node (.node (.node (.leaf 69806171219648)
  (.leaf 75865694601330)) (.node (.leaf 14759375353270) (.empty))) (.node (.node (.leaf
  21592706381446) (.empty)) (.node (.leaf 333109041296794) (.empty))))) (.node (.node (.node
  (.node (.leaf 27923665298335) (.leaf 431873109482714)) (.node (.leaf 38409884609415) (.empty)))
  (.node (.node (.leaf 57554668537128) (.empty)) (.node (.leaf 182596856550277) (.empty)))) (.node
  (.node (.node (.leaf 46630411507793) (.leaf 305379787253610)) (.node (.leaf 30194066659970)
  (.empty))) (.node (.node (.leaf 128387575719347) (.empty)) (.node (.leaf 64135726036638)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 129454206503468) (.leaf 29770133857440))
  (.node (.leaf 247727846789461) (.empty))) (.node (.node (.leaf 80345368680280) (.empty)) (.node
  (.leaf 243724460029358) (.empty)))) (.node (.node (.node (.leaf 17413331693562) (.leaf
  262646597532143)) (.node (.leaf 17556631489839) (.empty))) (.node (.node (.leaf 106782910962542)
  (.empty)) (.node (.leaf 38847760771372) (.empty))))) (.node (.node (.node (.node (.leaf
  66399699849791) (.leaf 446598112035240)) (.node (.leaf 24205669687902) (.empty))) (.node (.node
  (.leaf 19994459078715) (.empty)) (.node (.leaf 310264807211738) (.empty)))) (.node (.node (.node
  (.leaf 54161681187476) (.empty)) (.node (.leaf 10515092042508) (.empty))) (.node (.node (.leaf
  37566198509516) (.empty)) (.node (.leaf 43810892255926) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 151461338954927) (.leaf 44783128087775)) (.node (.leaf
  93827666399528) (.empty))) (.node (.node (.leaf 128353130796878) (.empty)) (.node (.leaf
  53964357539330) (.empty)))) (.node (.node (.node (.leaf 46701424807244) (.leaf 40107649413631))
  (.node (.leaf 9942374077868) (.empty))) (.node (.node (.leaf 3326466902219507) (.empty)) (.node
  (.leaf 39927230366742) (.empty))))) (.node (.node (.node (.node (.leaf 19048363635428) (.leaf
  264455032576264)) (.node (.leaf 30880835686531) (.empty))) (.node (.node (.leaf 29618094727096)
  (.empty)) (.node (.leaf 71442966706608) (.empty)))) (.node (.node (.node (.leaf 44191054281773)
  (.empty)) (.node (.leaf 86829676510150) (.empty))) (.node (.node (.leaf 56840032737560)
  (.empty)) (.node (.leaf 85437648706904) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  17545524366169) (.leaf 45091011956868)) (.node (.leaf 9231577513296) (.empty))) (.node (.node
  (.leaf 43772317441316) (.empty)) (.node (.leaf 416310370541585) (.empty)))) (.node (.node (.node
  (.leaf 119498218428116) (.leaf 230626651291288)) (.node (.leaf 62727648276270) (.empty))) (.node
  (.node (.leaf 236017187049418) (.empty)) (.node (.leaf 40115238151615) (.empty))))) (.node
  (.node (.node (.node (.leaf 23772404242550) (.leaf 135660030175365)) (.node (.leaf
  17737562898687) (.empty))) (.node (.node (.leaf 67566340556707) (.empty)) (.node (.leaf
  20744017330008) (.empty)))) (.node (.node (.node (.leaf 21317866688821) (.empty)) (.node (.leaf
  104577312408663) (.empty))) (.node (.node (.leaf 425083728152615) (.empty)) (.node (.leaf
  57976124285754) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  53677541679285) (.leaf 13828943208758)) (.node (.leaf 18500233212705) (.empty))) (.node (.node
  (.leaf 26674514906898) (.empty)) (.node (.leaf 12209388608626) (.empty)))) (.node (.node (.node
  (.leaf 57209763839839) (.leaf 36365157750107)) (.node (.leaf 598883986998910) (.empty))) (.node
  (.node (.leaf 212863824221010) (.empty)) (.node (.leaf 77343943568926) (.empty))))) (.node
  (.node (.node (.node (.leaf 77900222446040) (.leaf 146356250546010)) (.node (.leaf
  23409901478312) (.empty))) (.node (.node (.leaf 94177538252018) (.empty)) (.node (.leaf
  57162927058729) (.empty)))) (.node (.node (.node (.leaf 34328780673978) (.leaf
  10708747731511597)) (.node (.leaf 29284856259936) (.empty))) (.node (.node (.leaf
  32350596396434) (.empty)) (.node (.leaf 130922555684813) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 429142311401338) (.leaf 18576609521752)) (.node (.leaf 65645348480531)
  (.empty))) (.node (.node (.leaf 29658725873399) (.empty)) (.node (.leaf 178456578758662)
  (.empty)))) (.node (.node (.node (.leaf 20211411507611) (.leaf 323330716336810)) (.node (.leaf
  473261515751740) (.empty))) (.node (.node (.leaf 44264250315550) (.empty)) (.node (.leaf
  128534477563806) (.empty))))) (.node (.node (.node (.node (.leaf 40177839170846) (.leaf
  61445099384735)) (.node (.leaf 56655715228411) (.empty))) (.node (.node (.leaf 626347193897154)
  (.empty)) (.node (.leaf 43045797676710) (.empty)))) (.node (.node (.node (.leaf 10635981658536)
  (.empty)) (.node (.leaf 36676548135572) (.empty))) (.node (.node (.leaf 28516796118987)
  (.empty)) (.node (.leaf 37301173418329) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 75028378007168) (.leaf 206421534074943)) (.node (.leaf 75072528021490) (.empty))) (.node
  (.node (.leaf 118557794501675) (.empty)) (.node (.leaf 56254838454048) (.empty)))) (.node (.node
  (.node (.leaf 30626939082321) (.leaf 120082382408571)) (.node (.leaf 56442815721948) (.empty)))
  (.node (.node (.leaf 266276344363694) (.empty)) (.node (.leaf 101522449928318) (.empty)))))
  (.node (.node (.node (.node (.leaf 56237675268320) (.leaf 323821220359590)) (.node (.leaf
  10213393455207) (.empty))) (.node (.node (.leaf 33697566165721) (.empty)) (.node (.leaf
  151979807995888) (.empty)))) (.node (.node (.node (.leaf 39876082122822) (.empty)) (.node (.leaf
  18251027535539) (.empty))) (.node (.node (.leaf 33985194668668) (.empty)) (.node (.leaf
  35299407905545) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 232078109350669) (.leaf
  165344420848379)) (.node (.leaf 11124844220500) (.empty))) (.node (.node (.leaf 48792818174481)
  (.empty)) (.node (.leaf 151672403720260) (.empty)))) (.node (.node (.node (.leaf
  194820650125890) (.leaf 88803583153645)) (.node (.leaf 13924616595188) (.empty))) (.node (.node
  (.leaf 135254937870254) (.empty)) (.node (.leaf 696141190687936) (.empty))))) (.node (.node
  (.node (.node (.leaf 101029004328077) (.leaf 191410413003882)) (.node (.leaf 137530962358288)
  (.empty))) (.node (.node (.leaf 90375316613783) (.empty)) (.node (.leaf 17981789674298)
  (.empty)))) (.node (.node (.node (.leaf 421403544872169) (.empty)) (.node (.leaf 20851003126414)
  (.empty))) (.node (.node (.leaf 31070022466365) (.empty)) (.node (.leaf 25627283210453)
  (.empty)))))))))

/-- Certificate definition `mergedSub00_3`. -/
def mergedSub00_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 511061397621063) (.leaf
  23574890059749)) (.node (.leaf 72282523029481) (.empty))) (.node (.node (.leaf 21399767828564)
  (.empty)) (.node (.leaf 46239863194532) (.empty)))) (.node (.node (.node (.leaf 59583570015939)
  (.leaf 155134140156016)) (.node (.leaf 39218415442264) (.empty))) (.node (.node (.leaf
  99180779827008) (.empty)) (.node (.leaf 20529616388579) (.empty))))) (.node (.node (.node (.node
  (.leaf 23218761075740) (.leaf 99467776821020)) (.node (.leaf 12401415535023) (.empty))) (.node
  (.node (.leaf 37639870372499) (.empty)) (.node (.leaf 117652386888756) (.empty)))) (.node (.node
  (.node (.leaf 8297036231179) (.leaf 422317841581667)) (.node (.leaf 45502879776215) (.empty)))
  (.node (.node (.leaf 222414950783196) (.empty)) (.node (.leaf 103129203015141) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 114907431751001) (.leaf 23880846396717)) (.node (.leaf
  524651634177584) (.empty))) (.node (.node (.leaf 34384178517928) (.empty)) (.node (.leaf
  32335434758977) (.empty)))) (.node (.node (.node (.leaf 30677633330045) (.leaf 190837723807719))
  (.node (.leaf 84246740690072) (.empty))) (.node (.node (.leaf 217204729093557) (.empty)) (.node
  (.leaf 65124761494685) (.empty))))) (.node (.node (.node (.node (.leaf 45532931537760) (.leaf
  177755214775452)) (.node (.leaf 19082804929136) (.empty))) (.node (.node (.leaf 25183985995434)
  (.empty)) (.node (.leaf 102899854294753) (.empty)))) (.node (.node (.node (.leaf 23247745663239)
  (.empty)) (.node (.leaf 375587450790198) (.empty))) (.node (.node (.leaf 22295209483414)
  (.empty)) (.node (.leaf 57988527713636) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 103919151056267) (.leaf 78970128730074)) (.node (.leaf 129767919306322) (.empty))) (.node
  (.node (.leaf 838472139882828) (.empty)) (.node (.leaf 22501250637440) (.empty)))) (.node (.node
  (.node (.leaf 35547368434879) (.leaf 323276556050412)) (.node (.leaf 12011704858904) (.empty)))
  (.node (.node (.leaf 54532072569909) (.empty)) (.node (.leaf 137279709625672) (.empty)))))
  (.node (.node (.node (.node (.leaf 25994476987556) (.leaf 698158176998971)) (.node (.leaf
  24094064537151) (.empty))) (.node (.node (.leaf 45231675218586) (.empty)) (.node (.leaf
  299281664276079) (.empty)))) (.node (.node (.node (.leaf 31918849465471) (.empty)) (.node (.leaf
  18856346541464) (.empty))) (.node (.node (.leaf 26768386502978) (.empty)) (.node (.leaf
  51318883661584) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 35186279205474) (.leaf
  29547759619964)) (.node (.leaf 48883297198040) (.empty))) (.node (.node (.leaf 181417721280780)
  (.empty)) (.node (.leaf 898309861919582) (.empty)))) (.node (.node (.node (.leaf 39632306774618)
  (.leaf 205716497252743)) (.node (.leaf 23209476643394) (.empty))) (.node (.node (.leaf
  105179767894526) (.empty)) (.node (.leaf 159773270517426) (.empty))))) (.node (.node (.node
  (.node (.leaf 17710503988672) (.leaf 19337085972106108)) (.node (.leaf 12439156710280)
  (.empty))) (.node (.node (.leaf 77601563676806) (.empty)) (.node (.leaf 51456282989477)
  (.empty)))) (.node (.node (.node (.leaf 826916130244403) (.empty)) (.node (.leaf 11556690667836)
  (.empty))) (.node (.node (.leaf 26534474446774) (.empty)) (.node (.leaf 17832099676910)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 83697676474489) (.leaf
  58960268329800)) (.node (.leaf 88397899445304) (.empty))) (.node (.node (.leaf 30286025245363)
  (.empty)) (.node (.leaf 111863938948146) (.empty)))) (.node (.node (.node (.leaf 34738446902495)
  (.leaf 39220039812832)) (.node (.leaf 14702208384045) (.empty))) (.node (.node (.leaf
  738677785542089) (.empty)) (.node (.leaf 29704679823683) (.empty))))) (.node (.node (.node
  (.node (.leaf 22117469525272) (.leaf 238903722200050)) (.node (.leaf 21378537739649) (.empty)))
  (.node (.node (.leaf 43469898364402) (.empty)) (.node (.leaf 35589035881222) (.empty)))) (.node
  (.node (.node (.leaf 41712249460726) (.leaf 799001162158697)) (.node (.leaf 49828992053853)
  (.empty))) (.node (.node (.leaf 155443319526817) (.empty)) (.node (.leaf 102870322982778)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 43783065163089) (.leaf 51446484288714))
  (.node (.leaf 31566269755774) (.empty))) (.node (.node (.leaf 47201449521714) (.empty)) (.node
  (.leaf 246997615713582) (.empty)))) (.node (.node (.node (.leaf 39108592375803) (.leaf
  484523027650942)) (.node (.leaf 342709569083512) (.empty))) (.node (.node (.leaf 48689650447566)
  (.empty)) (.node (.leaf 59490544492814) (.empty))))) (.node (.node (.node (.node (.leaf
  27199546920126) (.leaf 60400258811412)) (.node (.leaf 7504722096434) (.empty))) (.node (.node
  (.leaf 39327327639366) (.empty)) (.node (.leaf 17342980535391) (.empty)))) (.node (.node (.node
  (.leaf 15731050119977) (.empty)) (.node (.leaf 19063983156556) (.empty))) (.node (.node (.leaf
  325016321688831) (.empty)) (.node (.leaf 81559969381434) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 396695202095048) (.leaf 26318204546926)) (.node (.leaf
  43836908658914) (.empty))) (.node (.node (.leaf 85439567920279) (.empty)) (.node (.leaf
  25380457857514) (.empty)))) (.node (.node (.node (.leaf 23227061469564) (.leaf 115879858316984))
  (.node (.leaf 35785222878169) (.empty))) (.node (.node (.leaf 601120615608043) (.empty)) (.node
  (.leaf 429800615122524) (.empty))))) (.node (.node (.node (.node (.leaf 2539839685814930) (.leaf
  55368756772975)) (.node (.leaf 14254321364301) (.empty))) (.node (.node (.leaf 22142616488410)
  (.empty)) (.node (.leaf 40786301418489) (.empty)))) (.node (.node (.node (.leaf 11707508142538)
  (.empty)) (.node (.leaf 33265737784746) (.empty))) (.node (.node (.leaf 21684776349087)
  (.empty)) (.node (.leaf 237103526960574) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  148224315674344) (.leaf 91524000717404)) (.node (.leaf 9981740219924) (.empty))) (.node (.node
  (.leaf 189825128636627) (.empty)) (.node (.leaf 143774792706568) (.empty)))) (.node (.node
  (.node (.leaf 21409216914106) (.leaf 259279736778721)) (.node (.leaf 37612321880230) (.empty)))
  (.node (.node (.leaf 34451866274132) (.empty)) (.node (.leaf 489191327822297) (.empty)))))
  (.node (.node (.node (.node (.leaf 115825035211321) (.leaf 48638810242563)) (.node (.leaf
  50114045956513) (.empty))) (.node (.node (.leaf 133681154473406) (.empty)) (.node (.leaf
  247543360782523) (.empty)))) (.node (.node (.node (.leaf 16920405100344) (.empty)) (.node (.leaf
  20300519981362) (.empty))) (.node (.node (.leaf 35158525941851) (.empty)) (.node (.leaf
  33114173828530) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  283525425596770) (.leaf 109613765679111)) (.node (.leaf 24379232108965) (.empty))) (.node (.node
  (.leaf 72653061242430) (.empty)) (.node (.leaf 247874585824726) (.empty)))) (.node (.node (.node
  (.leaf 754246770186182) (.leaf 35058983669549)) (.node (.leaf 15332705371274) (.empty))) (.node
  (.node (.leaf 47694838219115) (.empty)) (.node (.leaf 20113959471736) (.empty))))) (.node (.node
  (.node (.node (.leaf 52965489787478) (.leaf 445742276016414)) (.node (.leaf 9070432550117)
  (.empty))) (.node (.node (.leaf 35000047247407) (.empty)) (.node (.leaf 54359271674438)
  (.empty)))) (.node (.node (.node (.leaf 68952172192153) (.leaf 227655861222625)) (.node (.leaf
  25834128023830) (.empty))) (.node (.node (.leaf 468148974207039) (.empty)) (.node (.leaf
  271076347985696) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 20075767888878) (.leaf
  1083678940376390)) (.node (.leaf 24490945070040) (.empty))) (.node (.node (.leaf 23240987935227)
  (.empty)) (.node (.leaf 31047398778524) (.empty)))) (.node (.node (.node (.leaf 789381915091066)
  (.leaf 158550045175673)) (.node (.leaf 40497013906011) (.empty))) (.node (.node (.leaf
  181312363252578) (.empty)) (.node (.leaf 36829382651118) (.empty))))) (.node (.node (.node
  (.node (.leaf 48194651559982) (.leaf 115653574202873)) (.node (.leaf 29069298080248) (.empty)))
  (.node (.node (.leaf 35178855745937) (.empty)) (.node (.leaf 67438987232963) (.empty)))) (.node
  (.node (.node (.leaf 27787489254703) (.empty)) (.node (.leaf 54467119380088) (.empty))) (.node
  (.node (.leaf 78941466937742) (.empty)) (.node (.leaf 300791290092400) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 85709884708764) (.leaf 46868271297066)) (.node (.leaf
  80757089805321) (.empty))) (.node (.node (.leaf 105426499417744) (.empty)) (.node (.leaf
  49645130718180) (.empty)))) (.node (.node (.node (.leaf 77304565594425) (.leaf 110208375479976))
  (.node (.leaf 22481211198918) (.empty))) (.node (.node (.leaf 293722951121738) (.empty)) (.node
  (.leaf 134071793632911) (.empty))))) (.node (.node (.node (.node (.leaf 24956858031636) (.leaf
  37251433736051)) (.node (.leaf 33019451527077) (.empty))) (.node (.node (.leaf 37973236284761)
  (.empty)) (.node (.leaf 188738318799390) (.empty)))) (.node (.node (.node (.leaf 12424559797568)
  (.empty)) (.node (.leaf 34215408556307) (.empty))) (.node (.node (.leaf 29675176123972)
  (.empty)) (.node (.leaf 27102274766942) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  32192790470558) (.leaf 29963067868702)) (.node (.leaf 379789110707236) (.empty))) (.node (.node
  (.leaf 41029607405494) (.empty)) (.node (.leaf 174608503380312) (.empty)))) (.node (.node (.node
  (.leaf 169046377641758) (.leaf 125619240371078)) (.node (.leaf 61791377852631) (.empty))) (.node
  (.node (.leaf 75741045021377) (.empty)) (.node (.leaf 53135158759780) (.empty))))) (.node (.node
  (.node (.node (.leaf 20282882987186) (.leaf 242831131180206)) (.node (.leaf 160985642243576)
  (.empty))) (.node (.node (.leaf 177772920541667) (.empty)) (.node (.leaf 40969240290395)
  (.empty)))) (.node (.node (.node (.leaf 12687194529176) (.empty)) (.node (.leaf 165568021943060)
  (.empty))) (.node (.node (.leaf 36781891308962) (.empty)) (.node (.leaf 17410097544848)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 437978927250741) (.leaf
  18845232334833)) (.node (.leaf 61077569105178) (.empty))) (.node (.node (.leaf 264720958070635)
  (.empty)) (.node (.leaf 77408864574504) (.empty)))) (.node (.node (.node (.leaf 25112668103220)
  (.leaf 22852598201694)) (.node (.leaf 13061373074211) (.empty))) (.node (.node (.leaf
  126098986803942) (.empty)) (.node (.leaf 312886252522248) (.empty))))) (.node (.node (.node
  (.node (.leaf 14874925593797) (.leaf 185217905170814)) (.node (.leaf 45534236465334) (.empty)))
  (.node (.node (.leaf 42858646247382) (.empty)) (.node (.leaf 188324542727720) (.empty)))) (.node
  (.node (.node (.leaf 28988976134308) (.empty)) (.node (.leaf 43383174868435) (.empty))) (.node
  (.node (.leaf 18532931308879) (.empty)) (.node (.leaf 61956428479135) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 115743921763436) (.leaf 39269335130264)) (.node (.leaf
  25901184475704) (.empty))) (.node (.node (.leaf 51451194280263) (.empty)) (.node (.leaf
  993057015689816) (.empty)))) (.node (.node (.node (.leaf 19280000268939) (.leaf
  237310748727969)) (.node (.leaf 44085849043388) (.empty))) (.node (.node (.leaf 19690180686950)
  (.empty)) (.node (.leaf 105437048746428) (.empty))))) (.node (.node (.node (.node (.leaf
  46386577142933) (.leaf 298620065715655)) (.node (.leaf 37650091874110) (.empty))) (.node (.node
  (.leaf 155258341766553) (.empty)) (.node (.leaf 41483533965056) (.empty)))) (.node (.node (.node
  (.leaf 44601435681241) (.empty)) (.node (.leaf 19967368314240) (.empty))) (.node (.node (.leaf
  46482601348668) (.empty)) (.node (.leaf 50205517919669) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 94151226534250) (.leaf 15446922200233)) (.node (.leaf
  88511130481385) (.empty))) (.node (.node (.leaf 137199716616944) (.empty)) (.node (.leaf
  100547455180353) (.empty)))) (.node (.node (.node (.leaf 13509861100843) (.leaf
  173447771734832)) (.node (.leaf 33790057784992) (.empty))) (.node (.node (.leaf
  2787296135446663) (.empty)) (.node (.leaf 100146775273752) (.empty))))) (.node (.node (.node
  (.node (.leaf 146204923010826) (.leaf 46608121561768)) (.node (.leaf 35832956919037) (.empty)))
  (.node (.node (.leaf 63616239019852) (.empty)) (.node (.leaf 37395551949748) (.empty)))) (.node
  (.node (.node (.leaf 37649770951759) (.empty)) (.node (.leaf 13873069832989) (.empty))) (.node
  (.node (.leaf 26464274602737) (.empty)) (.node (.leaf 121308603948543) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 145291092519163) (.leaf 49909247954761)) (.node (.leaf
  18715652929217) (.empty))) (.node (.node (.leaf 558275237841377) (.empty)) (.node (.leaf
  113993279131894) (.empty)))) (.node (.node (.node (.leaf 21564795980162) (.leaf
  8311355961008228)) (.node (.leaf 15981705702170) (.empty))) (.node (.node (.leaf 56817662388759)
  (.empty)) (.node (.leaf 203707439844840) (.empty))))) (.node (.node (.node (.node (.leaf
  98347840446105) (.leaf 83790871976632)) (.node (.leaf 95177409478484) (.empty))) (.node (.node
  (.leaf 272978036802646) (.empty)) (.node (.leaf 23786138595100) (.empty)))) (.node (.node (.node
  (.leaf 10474526161725) (.empty)) (.node (.leaf 11280967571911) (.empty))) (.node (.node (.leaf
  31575855064357) (.empty)) (.node (.leaf 35281913154046) (.empty)))))))))

/-- Certificate definition `mergedSub00_4`. -/
def mergedSub00_4 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1803292587889884) (.leaf
  13025891927031)) (.node (.leaf 56325005194094) (.empty))) (.node (.node (.leaf 90695683285725)
  (.empty)) (.node (.leaf 14439618527793) (.empty)))) (.node (.node (.node (.leaf 43850676351694)
  (.leaf 442823847744581)) (.node (.leaf 20125038261667) (.empty))) (.node (.node (.leaf
  114063371330504) (.empty)) (.node (.leaf 110449236593780) (.empty))))) (.node (.node (.node
  (.node (.leaf 32338313205256) (.leaf 161639136109136)) (.node (.leaf 73910125082851) (.empty)))
  (.node (.node (.leaf 356728976127504) (.empty)) (.node (.leaf 119001313595244) (.empty))))
  (.node (.node (.node (.leaf 45024277184443) (.leaf 892769411826252)) (.node (.leaf
  8981926131784) (.empty))) (.node (.node (.leaf 93289017197993) (.empty)) (.node (.leaf
  253925522983449) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 84171719668844) (.leaf
  27240057164916)) (.node (.leaf 151272599096893) (.empty))) (.node (.node (.leaf
  1893074072427497) (.empty)) (.node (.leaf 26918669891617) (.empty)))) (.node (.node (.node
  (.leaf 9694987040812) (.leaf 4388158500503976)) (.node (.leaf 15982926325336) (.empty))) (.node
  (.node (.leaf 55448345240463) (.empty)) (.node (.leaf 32417886231165) (.empty))))) (.node (.node
  (.node (.node (.leaf 61361658532374) (.leaf 344957824554287)) (.node (.leaf 91783303861477)
  (.empty))) (.node (.node (.leaf 24901385265777) (.empty)) (.node (.leaf 400269601158694)
  (.empty)))) (.node (.node (.node (.leaf 24802574353983) (.empty)) (.node (.leaf 48130614684600)
  (.empty))) (.node (.node (.leaf 22576125884596) (.empty)) (.node (.leaf 102638509874828)
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 80134458226989) (.leaf
  38841949347732)) (.node (.leaf 22296054998769) (.empty))) (.node (.node (.leaf 301432327762571)
  (.empty)) (.node (.leaf 67333177611079) (.empty)))) (.node (.node (.node (.leaf 33357963795318)
  (.leaf 47451064816557)) (.node (.leaf 18389074557223) (.empty))) (.node (.node (.leaf
  171124881002479) (.empty)) (.node (.leaf 219052886218158) (.empty))))) (.node (.node (.node
  (.node (.leaf 43798630796567) (.leaf 92797057674777)) (.node (.leaf 44012497149186) (.empty)))
  (.node (.node (.leaf 26751192639720) (.empty)) (.node (.leaf 36358748081438) (.empty)))) (.node
  (.node (.node (.leaf 10684859533172) (.empty)) (.node (.leaf 73710254521902) (.empty))) (.node
  (.node (.leaf 40982559529238) (.empty)) (.node (.leaf 69331218235560) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 37999147296789) (.leaf 32026902493245)) (.node (.leaf
  27238419299115) (.empty))) (.node (.node (.leaf 126926084422925) (.empty)) (.node (.leaf
  198550604747013) (.empty)))) (.node (.node (.node (.leaf 29060089315199) (.leaf
  204624635063074)) (.node (.leaf 194718285315414) (.empty))) (.node (.node (.leaf 48615154731999)
  (.empty)) (.node (.leaf 77915804586413) (.empty))))) (.node (.node (.node (.node (.leaf
  36582375489014) (.leaf 125935455891264)) (.node (.leaf 10825757095042) (.empty))) (.node (.node
  (.leaf 76817076133337) (.empty)) (.node (.leaf 135192780605268) (.empty)))) (.node (.node (.node
  (.leaf 14927160150620) (.empty)) (.node (.leaf 156159408011989) (.empty))) (.node (.node (.leaf
  62478667957783) (.empty)) (.node (.leaf 43747473487105) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 127671407036885) (.leaf 124529348494267)) (.node (.leaf
  19244871815863) (.empty))) (.node (.node (.leaf 31721018683902) (.empty)) (.node (.leaf
  30809932440873) (.empty)))) (.node (.node (.node (.leaf 1152698545244541) (.leaf
  35467997899168)) (.node (.leaf 47388433818249) (.empty))) (.node (.node (.leaf 130913944021483)
  (.empty)) (.node (.leaf 106147139093716) (.empty))))) (.node (.node (.node (.node (.leaf
  105268390243953) (.leaf 304383185751299)) (.node (.leaf 6720202774030) (.empty))) (.node (.node
  (.leaf 58500495440330) (.empty)) (.node (.leaf 137766788773258) (.empty)))) (.node (.node (.node
  (.leaf 7958379632405) (.leaf 613923061061881)) (.node (.leaf 30259807245697) (.empty))) (.node
  (.node (.leaf 70268414273219) (.empty)) (.node (.leaf 456539622526677) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 793932745749239) (.leaf 27051975499946)) (.node (.leaf
  18864716539674) (.empty))) (.node (.node (.leaf 31503844156705) (.empty)) (.node (.leaf
  40794549412156) (.empty)))) (.node (.node (.node (.leaf 46798134240692) (.leaf 179223174037571))
  (.node (.leaf 62613877082000) (.empty))) (.node (.node (.leaf 175657699266096) (.empty)) (.node
  (.leaf 377475720133800) (.empty))))) (.node (.node (.node (.node (.leaf 96786835034541) (.leaf
  269545213760042)) (.node (.leaf 58553610168770) (.empty))) (.node (.node (.leaf 68575783426446)
  (.empty)) (.node (.leaf 26312011233418) (.empty)))) (.node (.node (.node (.leaf 43092753645624)
  (.empty)) (.node (.leaf 46366006523322) (.empty))) (.node (.node (.leaf 31449850923599)
  (.empty)) (.node (.leaf 89317909925077) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 27489522932040) (.leaf 82921821266994)) (.node (.leaf 658592914463760) (.empty))) (.node
  (.node (.leaf 66147864625436) (.empty)) (.node (.leaf 63560009752654) (.empty)))) (.node (.node
  (.node (.leaf 26462326797504) (.leaf 41641673080350)) (.node (.leaf 12122296133402) (.empty)))
  (.node (.node (.leaf 1267454799194053) (.empty)) (.node (.leaf 93007560166719) (.empty)))))
  (.node (.node (.node (.node (.leaf 100139153400436) (.leaf 134553676457331)) (.node (.leaf
  10902315466782) (.empty))) (.node (.node (.leaf 37992976804892) (.empty)) (.node (.leaf
  30284214900165) (.empty)))) (.node (.node (.node (.leaf 34630436230595) (.empty)) (.node (.leaf
  175803618262824) (.empty))) (.node (.node (.leaf 54751899623156) (.empty)) (.node (.leaf
  19797489743570) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 21706637578836) (.leaf
  42496693076057)) (.node (.leaf 22475105106868) (.empty))) (.node (.node (.leaf 28246254307831)
  (.empty)) (.node (.leaf 174841882621809) (.empty)))) (.node (.node (.node (.leaf
  157575183244069) (.leaf 98580011590391)) (.node (.leaf 29572899359984) (.empty))) (.node (.node
  (.leaf 435307332660061) (.empty)) (.node (.leaf 224957914235857) (.empty))))) (.node (.node
  (.node (.node (.leaf 31277064297316) (.leaf 85341959998422)) (.node (.leaf 15625405135992)
  (.empty))) (.node (.node (.leaf 53244731086920) (.empty)) (.node (.leaf 25607239711793)
  (.empty)))) (.node (.node (.node (.leaf 35925489932893) (.empty)) (.node (.leaf 56458779314842)
  (.empty))) (.node (.node (.leaf 325168205046134) (.empty)) (.node (.leaf 20402589007828)
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 509744050570970)
  (.leaf 15572228278808)) (.node (.leaf 126707520278630) (.empty))) (.node (.node (.leaf
  12163785930437) (.empty)) (.node (.leaf 27544991186676) (.empty)))) (.node (.node (.node (.leaf
  66293975782673) (.leaf 164334810418008)) (.node (.leaf 53617402784496) (.empty))) (.node (.node
  (.leaf 36127030466748) (.empty)) (.node (.leaf 71014584972416) (.empty))))) (.node (.node (.node
  (.node (.leaf 97186067950725) (.leaf 196676774539394)) (.node (.leaf 83726650215978) (.empty)))
  (.node (.node (.leaf 48890014489509) (.empty)) (.node (.leaf 85186756902974) (.empty)))) (.node
  (.node (.node (.leaf 14731824124774) (.leaf 1194132704002411)) (.node (.leaf 34330942699599)
  (.empty))) (.node (.node (.leaf 141884486906414) (.empty)) (.node (.leaf 35388288991986)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 74167744142012) (.leaf 39349807800698))
  (.node (.leaf 75247792199736) (.empty))) (.node (.node (.leaf 70275656417279) (.empty)) (.node
  (.leaf 107669159905579) (.empty)))) (.node (.node (.node (.leaf 14340981300577) (.leaf
  602062918683095)) (.node (.leaf 17969960930087) (.empty))) (.node (.node (.leaf 302528135626885)
  (.empty)) (.node (.leaf 100242854904138) (.empty))))) (.node (.node (.node (.node (.leaf
  28570598143680) (.leaf 184205098501208)) (.node (.leaf 123135582119050) (.empty))) (.node (.node
  (.leaf 35560913828129) (.empty)) (.node (.leaf 72241812790007) (.empty)))) (.node (.node (.node
  (.leaf 24331859718858) (.empty)) (.node (.leaf 12473033172031) (.empty))) (.node (.node (.leaf
  20003259682922) (.empty)) (.node (.leaf 26506540383007) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 228516992226304) (.leaf 199275334237228)) (.node (.leaf
  42467141241850) (.empty))) (.node (.node (.leaf 155720732643116) (.empty)) (.node (.leaf
  124866856539873) (.empty)))) (.node (.node (.node (.leaf 132843195793040) (.leaf
  33153498910636)) (.node (.leaf 9347865493391) (.empty))) (.node (.node (.leaf 124761140185700)
  (.empty)) (.node (.leaf 68446508851703) (.empty))))) (.node (.node (.node (.node (.leaf
  33512113136409) (.leaf 621698180827281)) (.node (.leaf 19838054828683) (.empty))) (.node (.node
  (.leaf 18260990663709) (.empty)) (.node (.leaf 57667356064472) (.empty)))) (.node (.node (.node
  (.leaf 790984493532392) (.empty)) (.node (.leaf 39496822252898) (.empty))) (.node (.node (.leaf
  22034070903577) (.empty)) (.node (.leaf 32103344632030) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 13787218761074) (.leaf 96624534227723)) (.node (.leaf 9367524890365)
  (.empty))) (.node (.node (.leaf 51024501915900) (.empty)) (.node (.leaf 1030636886820127)
  (.empty)))) (.node (.node (.node (.leaf 181508148289360) (.leaf 310475544463061)) (.node (.leaf
  17564193637820) (.empty))) (.node (.node (.leaf 98127800096437) (.empty)) (.node (.leaf
  73706116628777) (.empty))))) (.node (.node (.node (.node (.leaf 45084104853761) (.leaf
  438086961930511)) (.node (.leaf 47875531251335) (.empty))) (.node (.node (.leaf 47221553174367)
  (.empty)) (.node (.leaf 29405266493042) (.empty)))) (.node (.node (.node (.leaf 36148581334734)
  (.empty)) (.node (.leaf 42433929598556) (.empty))) (.node (.node (.leaf 95666792474867)
  (.empty)) (.node (.leaf 275212182446348) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 48716062431097) (.leaf 30220273439144)) (.node (.leaf 16813838245100)
  (.empty))) (.node (.node (.leaf 35590590653586) (.empty)) (.node (.leaf 17320077302641)
  (.empty)))) (.node (.node (.node (.leaf 162256288533010) (.leaf 95911797019329)) (.node (.leaf
  77465744574707) (.empty))) (.node (.node (.leaf 967201343111732) (.empty)) (.node (.leaf
  42400992738830) (.empty))))) (.node (.node (.node (.node (.leaf 37967228959249) (.leaf
  186804845692821)) (.node (.leaf 27855702755264) (.empty))) (.node (.node (.leaf 53568492542018)
  (.empty)) (.node (.leaf 30538735119835) (.empty)))) (.node (.node (.node (.leaf 13577492253900)
  (.leaf 8812452368558397)) (.node (.leaf 34815439416334) (.empty))) (.node (.node (.leaf
  64498851835287) (.empty)) (.node (.leaf 118444736786013) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 85322376100353) (.leaf 34027594015156)) (.node (.leaf 104972871640787)
  (.empty))) (.node (.node (.leaf 50395568918240) (.empty)) (.node (.leaf 138755166667989)
  (.empty)))) (.node (.node (.node (.leaf 28049577568566) (.leaf 299763638623009)) (.node (.leaf
  344761817766308) (.empty))) (.node (.node (.leaf 214470643128795) (.empty)) (.node (.leaf
  142267566468058) (.empty))))) (.node (.node (.node (.node (.leaf 31102236262033) (.leaf
  45215709074058)) (.node (.leaf 7635640738989) (.empty))) (.node (.node (.leaf 5902724799043253)
  (.empty)) (.node (.leaf 20166957859717) (.empty)))) (.node (.node (.node (.leaf 13469298861534)
  (.empty)) (.node (.leaf 13576357864628) (.empty))) (.node (.node (.leaf 24044260719676)
  (.empty)) (.node (.leaf 67748921861115) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.leaf 66207325896003) (.leaf 76908903193774)) (.node (.leaf 88872083858552) (.empty))) (.node
  (.node (.leaf 114712393145149) (.empty)) (.node (.leaf 256321172713325) (.empty)))) (.node
  (.node (.node (.leaf 23988466541858) (.leaf 50868659467844)) (.node (.leaf 95791051986253)
  (.empty))) (.node (.node (.leaf 206848168519391) (.empty)) (.node (.leaf 50522604128559)
  (.empty))))) (.node (.node (.node (.node (.leaf 73484376828842) (.leaf 78402428378633)) (.node
  (.leaf 10257409768875) (.empty))) (.node (.node (.leaf 16798023075830) (.empty)) (.node (.leaf
  338194922524536) (.empty)))) (.node (.node (.node (.leaf 14160293953796) (.empty)) (.node (.leaf
  41401452378595) (.empty))) (.node (.node (.leaf 19433789595248) (.empty)) (.node (.leaf
  66663883135807) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 126381068734609) (.leaf
  82837715469752)) (.node (.leaf 36279638372670) (.empty))) (.node (.node (.leaf 31704316128888)
  (.empty)) (.node (.leaf 313465269915612) (.empty)))) (.node (.node (.node (.leaf 19535580360846)
  (.leaf 102242853856809)) (.node (.leaf 10751758525983) (.empty))) (.node (.node (.leaf
  55905956573715) (.empty)) (.node (.leaf 730479194066740) (.empty))))) (.node (.node (.node
  (.node (.leaf 61933587361684) (.leaf 90523662538460)) (.node (.leaf 49272879232883) (.empty)))
  (.node (.node (.leaf 69978989440731) (.empty)) (.node (.leaf 34180106309213) (.empty)))) (.node
  (.node (.node (.leaf 53533849248362) (.empty)) (.node (.leaf 41143955651312) (.empty))) (.node
  (.node (.leaf 48648523783012) (.empty)) (.node (.leaf 13697992503209) (.empty)))))))))

/-- Certificate definition `mergedSub00_5`. -/
def mergedSub00_5 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 479753943061075) (.leaf
  31251457397429)) (.node (.leaf 50682735142114) (.empty))) (.node (.node (.leaf 69850184029736)
  (.empty)) (.node (.leaf 48532029289504) (.empty)))) (.node (.node (.node (.leaf 67563491290428)
  (.leaf 254726442934478)) (.node (.leaf 37032537202195) (.empty))) (.node (.node (.leaf
  37394563067027) (.empty)) (.node (.leaf 21878929802118) (.empty))))) (.node (.node (.node (.node
  (.leaf 14526721359348) (.leaf 87813697632386)) (.node (.leaf 15531059912587) (.empty))) (.node
  (.node (.leaf 36350901484137) (.empty)) (.node (.leaf 61599369689388) (.empty)))) (.node (.node
  (.node (.leaf 19508723263116) (.leaf 953554013312520)) (.node (.leaf 17052341553128) (.empty)))
  (.node (.node (.leaf 921586576894157) (.empty)) (.node (.leaf 48892218705912) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 42814885444135) (.leaf 93407382973700)) (.node (.leaf
  828762336786759) (.empty))) (.node (.node (.leaf 42421681393446) (.empty)) (.node (.leaf
  18463626236963) (.empty)))) (.node (.node (.node (.leaf 38630743648765) (.leaf 193661238522982))
  (.node (.leaf 21269910976032) (.empty))) (.node (.node (.leaf 374129844785168) (.empty)) (.node
  (.leaf 34870891951794) (.empty))))) (.node (.node (.node (.node (.leaf 23885143785899) (.leaf
  82865151191151)) (.node (.leaf 43376911274895) (.empty))) (.node (.node (.leaf 61060232593816)
  (.empty)) (.node (.leaf 78571490975145) (.empty)))) (.node (.node (.node (.leaf 47555264941224)
  (.empty)) (.node (.leaf 53583078179058) (.empty))) (.node (.node (.leaf 85929078927862)
  (.empty)) (.node (.leaf 101921719656947) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 244805817658584) (.leaf 43044940522000)) (.node (.leaf 31970952209182) (.empty)))
  (.node (.node (.leaf 601529946533193) (.empty)) (.node (.leaf 33645206646823) (.empty)))) (.node
  (.node (.node (.leaf 32245212918122) (.leaf 192749757589509)) (.node (.leaf 17514344880148)
  (.empty))) (.node (.node (.leaf 63046841087144) (.empty)) (.node (.leaf 418590465454053)
  (.empty))))) (.node (.node (.node (.node (.leaf 36511030042148) (.leaf 62253339549364)) (.node
  (.leaf 19503901399990) (.empty))) (.node (.node (.leaf 25488612231816) (.empty)) (.node (.leaf
  2222028974057933) (.empty)))) (.node (.node (.node (.leaf 18441686621334) (.empty)) (.node
  (.leaf 23338328462865) (.empty))) (.node (.node (.leaf 26932522413505) (.empty)) (.node (.leaf
  30547090793991) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 411367006689833) (.leaf
  30208686216828)) (.node (.leaf 28514680579216) (.empty))) (.node (.node (.leaf 69400405413505)
  (.empty)) (.node (.leaf 342279138783659) (.empty)))) (.node (.node (.node (.leaf 31722034638424)
  (.leaf 257621829889533)) (.node (.leaf 15369634799684) (.empty))) (.node (.node (.leaf
  70860618513902) (.empty)) (.node (.leaf 381610192107306) (.empty))))) (.node (.node (.node
  (.node (.leaf 24737294099979) (.leaf 1553536458279860)) (.node (.leaf 31138451103478) (.empty)))
  (.node (.node (.leaf 47907571427235) (.empty)) (.node (.leaf 148288732921716) (.empty)))) (.node
  (.node (.node (.leaf 59779051767170) (.empty)) (.node (.leaf 15790601605504) (.empty))) (.node
  (.node (.leaf 21347254895135) (.empty)) (.node (.leaf 16862172710494) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 210257981371411) (.leaf 29132363786641)) (.node
  (.leaf 41883002144903) (.empty))) (.node (.node (.leaf 298859818487160) (.empty)) (.node (.leaf
  62771098367302) (.empty)))) (.node (.node (.node (.leaf 57157300065017) (.leaf 39212716896696))
  (.node (.leaf 12553821219878) (.empty))) (.node (.node (.leaf 196511774391673) (.empty)) (.node
  (.leaf 58906655121040) (.empty))))) (.node (.node (.node (.node (.leaf 29783606588009) (.leaf
  1717491033127075)) (.node (.leaf 8819409282788) (.empty))) (.node (.node (.leaf 46576107199183)
  (.empty)) (.node (.leaf 63554597970069) (.empty)))) (.node (.node (.node (.leaf 320407490795066)
  (.leaf 940642778571974)) (.node (.leaf 20371906934914) (.empty))) (.node (.node (.leaf
  35665889752841) (.empty)) (.node (.leaf 75525970633816) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 52685357117860) (.leaf 117876480599110)) (.node (.leaf 108817046585367)
  (.empty))) (.node (.node (.leaf 64308139172712) (.empty)) (.node (.leaf 144740840320866)
  (.empty)))) (.node (.node (.node (.leaf 37460681068882) (.leaf 269250424942556)) (.node (.leaf
  72330775189668) (.empty))) (.node (.node (.leaf 58886183675486) (.empty)) (.node (.leaf
  68934693247040) (.empty))))) (.node (.node (.node (.node (.leaf 59262040616875) (.leaf
  302195836359472)) (.node (.leaf 9077368461126) (.empty))) (.node (.node (.leaf 32138994034812)
  (.empty)) (.node (.leaf 28627995745354) (.empty)))) (.node (.node (.node (.leaf 43965796122480)
  (.empty)) (.node (.leaf 8276184437368) (.empty))) (.node (.node (.leaf 66491175197277) (.empty))
  (.node (.leaf 287716478087121) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf
  53296803932975) (.leaf 20944968935880)) (.node (.leaf 29343763396329) (.empty))) (.node (.node
  (.leaf 63976462497966) (.empty)) (.node (.leaf 26070436433900) (.empty)))) (.node (.node (.node
  (.leaf 14097377554561) (.leaf 35679380960584)) (.node (.leaf 58781586398638) (.empty))) (.node
  (.node (.leaf 3322494134811213) (.empty)) (.node (.leaf 196854025814790) (.empty))))) (.node
  (.node (.node (.node (.leaf 214237222028218) (.leaf 121891966509130)) (.node (.leaf
  32250761154231) (.empty))) (.node (.node (.leaf 30198514526092) (.empty)) (.node (.leaf
  27174293599101) (.empty)))) (.node (.node (.node (.leaf 9123889202518) (.empty)) (.node (.leaf
  63163061002510) (.empty))) (.node (.node (.leaf 19637569734202) (.empty)) (.node (.leaf
  70505699089429) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42118321815536) (.leaf
  55221983315069)) (.node (.leaf 18766646499499) (.empty))) (.node (.node (.leaf 63465934675538)
  (.empty)) (.node (.leaf 99929752414686) (.empty)))) (.node (.node (.node (.leaf 15982885988473)
  (.leaf 139468807340151)) (.node (.leaf 959526763456916) (.empty))) (.node (.node (.leaf
  39568258009714) (.empty)) (.node (.leaf 225378161762985) (.empty))))) (.node (.node (.node
  (.node (.leaf 149133450613996) (.leaf 42351582892927)) (.node (.leaf 191324583375368) (.empty)))
  (.node (.node (.leaf 351506826630847) (.empty)) (.node (.leaf 44434753690636) (.empty)))) (.node
  (.node (.node (.leaf 42164248468302) (.empty)) (.node (.leaf 21556050045820) (.empty))) (.node
  (.node (.leaf 50702741275186) (.empty)) (.node (.leaf 18121978205888) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 135409764316789) (.leaf 38723940050634))
  (.node (.leaf 44222023987263) (.empty))) (.node (.node (.leaf 23878404980061) (.empty)) (.node
  (.leaf 2449447734590335) (.empty)))) (.node (.node (.node (.leaf 50833302463398) (.leaf
  24473961416953)) (.node (.leaf 9671384238090) (.empty))) (.node (.node (.leaf 23961185211470)
  (.empty)) (.node (.leaf 21356824790851) (.empty))))) (.node (.node (.node (.node (.leaf
  107294729373327) (.leaf 821628315082457)) (.node (.leaf 19773563241232) (.empty))) (.node (.node
  (.leaf 28443480516226) (.empty)) (.node (.leaf 54499836362601) (.empty)))) (.node (.node (.node
  (.leaf 41602943927985) (.leaf 282852131203263)) (.node (.leaf 18346948396125) (.empty))) (.node
  (.node (.leaf 361307186040272) (.empty)) (.node (.leaf 126244087952863) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 18822560816890) (.leaf 145639109496945)) (.node (.leaf
  54750656821053) (.empty))) (.node (.node (.leaf 40462441559709) (.empty)) (.node (.leaf
  309139846702222) (.empty)))) (.node (.node (.node (.leaf 80228493722900) (.leaf
  127272041264920)) (.node (.leaf 109483562333355) (.empty))) (.node (.node (.leaf 80371716985586)
  (.empty)) (.node (.leaf 59069237593113) (.empty))))) (.node (.node (.node (.node (.leaf
  63852115712858) (.leaf 77495861718099)) (.node (.leaf 35552712553998) (.empty))) (.node (.node
  (.leaf 19174187610510) (.empty)) (.node (.leaf 118949687942867) (.empty)))) (.node (.node (.node
  (.leaf 31242665936362) (.empty)) (.node (.leaf 93856209978751) (.empty))) (.node (.node (.leaf
  93209015652516) (.empty)) (.node (.leaf 81280659180673) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 187459268791688) (.leaf 62620094315492)) (.node (.leaf
  33967895462156) (.empty))) (.node (.node (.leaf 179620938905894) (.empty)) (.node (.leaf
  132194131507916) (.empty)))) (.node (.node (.node (.leaf 57117001673305) (.leaf
  662291613858157)) (.node (.leaf 12970469309472) (.empty))) (.node (.node (.leaf 702520863941986)
  (.empty)) (.node (.leaf 79896621811252) (.empty))))) (.node (.node (.node (.node (.leaf
  84016355759042) (.leaf 64591605267306)) (.node (.leaf 16149114259592) (.empty))) (.node (.node
  (.leaf 69757201238608) (.empty)) (.node (.leaf 47106501720705) (.empty)))) (.node (.node (.node
  (.leaf 11436658897968) (.empty)) (.node (.leaf 36676854877376) (.empty))) (.node (.node (.leaf
  30972968054579) (.empty)) (.node (.leaf 52055017720891) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 46272882120000) (.leaf 57040854193338)) (.node (.leaf 23023492179946)
  (.empty))) (.node (.node (.leaf 152429680038900) (.empty)) (.node (.leaf 197227715482694)
  (.empty)))) (.node (.node (.node (.leaf 297721096229907) (.leaf 353814029987473)) (.node (.leaf
  25994330451352) (.empty))) (.node (.node (.leaf 43249491467632) (.empty)) (.node (.leaf
  113542600500800) (.empty))))) (.node (.node (.node (.node (.leaf 20086171341195) (.leaf
  260812366605872)) (.node (.leaf 31426418883249) (.empty))) (.node (.node (.leaf 621029631651004)
  (.empty)) (.node (.leaf 31082777349662) (.empty)))) (.node (.node (.node (.leaf 26455271117429)
  (.empty)) (.node (.leaf 100364157538141) (.empty))) (.node (.node (.leaf 88053674207714)
  (.empty)) (.node (.leaf 16393090378498) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 122951673965393) (.leaf 11605774949617)) (.node (.leaf 261800186421612)
  (.empty))) (.node (.node (.leaf 103304553807905) (.empty)) (.node (.leaf 17030636698970)
  (.empty)))) (.node (.node (.node (.leaf 40012314725033) (.leaf 53754181122302)) (.node (.leaf
  25487246550698) (.empty))) (.node (.node (.leaf 188915361682084) (.empty)) (.node (.leaf
  90461484747347) (.empty))))) (.node (.node (.node (.node (.leaf 13912238107836) (.leaf
  267291202109568)) (.node (.leaf 49962935449223) (.empty))) (.node (.node (.leaf 73357269840029)
  (.empty)) (.node (.leaf 83645970836777) (.empty)))) (.node (.node (.node (.leaf 9188306457908)
  (.empty)) (.node (.leaf 54086473842861) (.empty))) (.node (.node (.leaf 35847922118613)
  (.empty)) (.node (.leaf 53792662016526) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  66989701649895) (.leaf 22340239898255)) (.node (.leaf 115147721587562) (.empty))) (.node (.node
  (.leaf 93534603921208) (.empty)) (.node (.leaf 152903154021540) (.empty)))) (.node (.node (.node
  (.leaf 17147384721206) (.leaf 580497854419116)) (.node (.leaf 36139647668499) (.empty))) (.node
  (.node (.leaf 30850588359576) (.empty)) (.node (.leaf 137863786339556) (.empty))))) (.node
  (.node (.node (.node (.leaf 30953422094320) (.leaf 557139709023263)) (.node (.leaf
  55151207773770) (.empty))) (.node (.node (.leaf 109989320061381) (.empty)) (.node (.leaf
  85562283519537) (.empty)))) (.node (.node (.node (.leaf 21011212169956) (.empty)) (.node (.leaf
  19778555910307) (.empty))) (.node (.node (.leaf 22039512528231) (.empty)) (.node (.leaf
  25436633616596) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 349029466093653)
  (.leaf 23417653771296)) (.node (.leaf 58032025495090) (.empty))) (.node (.node (.leaf
  52561452705342) (.empty)) (.node (.leaf 37833750200250) (.empty)))) (.node (.node (.node (.leaf
  49215128156532) (.leaf 81708575029939)) (.node (.leaf 57660054884162) (.empty))) (.node (.node
  (.leaf 801752352518073) (.empty)) (.node (.leaf 339296976594782) (.empty))))) (.node (.node
  (.node (.node (.leaf 349276794616726) (.leaf 44678549024981)) (.node (.leaf 17254873282749)
  (.empty))) (.node (.node (.leaf 38535963504707) (.empty)) (.node (.leaf 48971021999135)
  (.empty)))) (.node (.node (.node (.leaf 24217114144405) (.empty)) (.node (.leaf 43498540439106)
  (.empty))) (.node (.node (.leaf 14180024881605) (.empty)) (.node (.leaf 268097876528898)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 42512249011344) (.leaf 78351885349020))
  (.node (.leaf 45211419002408) (.empty))) (.node (.node (.leaf 396953999130589) (.empty)) (.node
  (.leaf 192676968153016) (.empty)))) (.node (.node (.node (.leaf 22992501496859) (.leaf
  322516427007760)) (.node (.leaf 26835173040237) (.empty))) (.node (.node (.leaf 138299457911804)
  (.empty)) (.node (.leaf 475720300742290) (.empty))))) (.node (.node (.node (.node (.leaf
  832766880831858) (.leaf 90918888914994)) (.node (.leaf 47371848782758) (.empty))) (.node (.node
  (.leaf 71032770077544) (.empty)) (.node (.leaf 43978409209036) (.empty)))) (.node (.node (.node
  (.leaf 11830055214268) (.empty)) (.node (.leaf 12628977304085) (.empty))) (.node (.node (.leaf
  17605805549722) (.empty)) (.node (.leaf 185135132666480) (.empty)))))))))

/-- Certificate definition `mergedSub00_6`. -/
def mergedSub00_6 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 638531019363839) (.leaf
  20814502291134)) (.node (.leaf 50819518936195) (.empty))) (.node (.node (.leaf 32206998299990)
  (.empty)) (.node (.leaf 264117775783967) (.empty)))) (.node (.node (.node (.leaf 23403018901055)
  (.leaf 110327268013832)) (.node (.leaf 24877955624851) (.empty))) (.node (.node (.leaf
  77440272439613) (.empty)) (.node (.leaf 52073299913270) (.empty))))) (.node (.node (.node (.node
  (.leaf 22612917279358) (.leaf 167012127729531)) (.node (.leaf 51995393243271) (.empty))) (.node
  (.node (.leaf 27218150402909) (.empty)) (.node (.leaf 202359306903443) (.empty)))) (.node (.node
  (.node (.leaf 38669381864949) (.leaf 382445662794153)) (.node (.leaf 16765289805744) (.empty)))
  (.node (.node (.leaf 38409918082637) (.empty)) (.node (.leaf 295478288609826) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 56534274029580) (.leaf 56801068944363)) (.node (.leaf
  402885641049118) (.empty))) (.node (.node (.leaf 43989519551566) (.empty)) (.node (.leaf
  147666809190803) (.empty)))) (.node (.node (.node (.leaf 23584698396846) (.leaf
  361998419339112)) (.node (.leaf 23239682038076) (.empty))) (.node (.node (.leaf 58985918797040)
  (.empty)) (.node (.leaf 27447907996025) (.empty))))) (.node (.node (.node (.node (.leaf
  37424987437037) (.leaf 195409113927863)) (.node (.leaf 15602102706763) (.empty))) (.node (.node
  (.leaf 29789547029276) (.empty)) (.node (.leaf 736647376899442) (.empty)))) (.node (.node (.node
  (.leaf 23614260182266) (.empty)) (.node (.leaf 26704829858510) (.empty))) (.node (.node (.leaf
  22356361628346) (.empty)) (.node (.leaf 35896368382828) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.leaf 30780706182364) (.leaf 16856019498788)) (.node (.leaf
  31526590003773) (.empty))) (.node (.node (.leaf 1237642147098874) (.empty)) (.node (.leaf
  24754942411514) (.empty)))) (.node (.node (.node (.leaf 29967308572048) (.leaf 302026827637569))
  (.node (.leaf 28516955861974) (.empty))) (.node (.node (.leaf 411311773611486) (.empty)) (.node
  (.leaf 295410351697703) (.empty))))) (.node (.node (.node (.node (.leaf 72945913198394) (.leaf
  67748069161190)) (.node (.leaf 38860909338618) (.empty))) (.node (.node (.leaf 98846127466314)
  (.empty)) (.node (.leaf 76109839284538) (.empty)))) (.node (.node (.node (.leaf 50893839141233)
  (.empty)) (.node (.leaf 15383336719512) (.empty))) (.node (.node (.leaf 56035800516543)
  (.empty)) (.node (.leaf 55616985261039) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  77535847889845) (.leaf 52460341336967)) (.node (.leaf 62081669898069) (.empty))) (.node (.node
  (.leaf 71173615585252) (.empty)) (.node (.leaf 291659873732608) (.empty)))) (.node (.node (.node
  (.leaf 47072427681792) (.leaf 548460589511195)) (.node (.leaf 45200859963917) (.empty))) (.node
  (.node (.leaf 33958974403964) (.empty)) (.node (.leaf 319245197143392) (.empty))))) (.node
  (.node (.node (.node (.leaf 25373845366764) (.leaf 602987379654260)) (.node (.leaf
  15828969824642) (.empty))) (.node (.node (.leaf 1208533862141316) (.empty)) (.node (.leaf
  54055828740293) (.empty)))) (.node (.node (.node (.leaf 17968592588446) (.empty)) (.node (.leaf
  10237833453213) (.empty))) (.node (.node (.leaf 29005476029921) (.empty)) (.node (.leaf
  28507898105324) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
  233331915159752) (.leaf 57234870605201)) (.node (.leaf 50402230177185) (.empty))) (.node (.node
  (.leaf 118708974614241) (.empty)) (.node (.leaf 30897631241592) (.empty)))) (.node (.node (.node
  (.leaf 106649039085993) (.leaf 58684752625888)) (.node (.leaf 29027763432655) (.empty))) (.node
  (.node (.leaf 62075437854787) (.empty)) (.node (.leaf 41968617238097) (.empty))))) (.node (.node
  (.node (.node (.leaf 11839921071009) (.leaf 117880822378305)) (.node (.leaf 37265678912973)
  (.empty))) (.node (.node (.leaf 79616969503562) (.empty)) (.node (.leaf 92130835405135)
  (.empty)))) (.node (.node (.node (.leaf 10996180224993) (.leaf 1755954871982232)) (.node (.leaf
  36737417405945) (.empty))) (.node (.node (.leaf 30325275138438) (.empty)) (.node (.leaf
  59976629900629) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 106086877257442) (.leaf
  33499686388704)) (.node (.leaf 275656940802288) (.empty))) (.node (.node (.leaf 53271290059608)
  (.empty)) (.node (.leaf 115066984544538) (.empty)))) (.node (.node (.node (.leaf 16504162439974)
  (.leaf 228213537763341)) (.node (.leaf 38946767447358) (.empty))) (.node (.node (.leaf
  190037685113909) (.empty)) (.node (.leaf 23153681003290) (.empty))))) (.node (.node (.node
  (.node (.leaf 33177600503937) (.leaf 128339634219734)) (.node (.leaf 269268637415932) (.empty)))
  (.node (.node (.leaf 37930270824038) (.empty)) (.node (.leaf 35417367880480) (.empty)))) (.node
  (.node (.node (.leaf 10426965953744) (.empty)) (.node (.leaf 20639214168331) (.empty))) (.node
  (.node (.leaf 39134783778812) (.empty)) (.node (.leaf 221748973737350) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 40814267819412) (.leaf 309740687381932)) (.node (.leaf
  49374330879513) (.empty))) (.node (.node (.leaf 39051821022850) (.empty)) (.node (.leaf
  34390838055437) (.empty)))) (.node (.node (.node (.leaf 81167247072639) (.leaf 109679529250496))
  (.node (.leaf 10257556184280) (.empty))) (.node (.node (.leaf 3721958893438659) (.empty)) (.node
  (.leaf 219095965887034) (.empty))))) (.node (.node (.node (.node (.leaf 85024764673931) (.leaf
  139251227142974)) (.node (.leaf 7499886346908) (.empty))) (.node (.node (.leaf 22520314641829)
  (.empty)) (.node (.leaf 54483605283940) (.empty)))) (.node (.node (.node (.leaf 39662176201986)
  (.empty)) (.node (.leaf 161078871674772) (.empty))) (.node (.node (.leaf 26705223413342)
  (.empty)) (.node (.leaf 199715262544873) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  32979755836124) (.leaf 45561092226993)) (.node (.leaf 37649445758540) (.empty))) (.node (.node
  (.leaf 65176474097850) (.empty)) (.node (.leaf 153386790049671) (.empty)))) (.node (.node (.node
  (.leaf 232366668587740) (.leaf 160319120746040)) (.node (.leaf 95151333376387) (.empty))) (.node
  (.node (.leaf 270943187928917) (.empty)) (.node (.leaf 276585366111655) (.empty))))) (.node
  (.node (.node (.node (.leaf 1564734820872596) (.leaf 38066296124283)) (.node (.leaf
  12898504901264) (.empty))) (.node (.node (.leaf 48625304365751) (.empty)) (.node (.leaf
  18026880801982) (.empty)))) (.node (.node (.node (.leaf 21230546626317) (.empty)) (.node (.leaf
  27688469377829) (.empty))) (.node (.node (.leaf 45738614182751) (.empty)) (.node (.leaf
  633962686878131) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
  267380311773762) (.leaf 36600106515120)) (.node (.leaf 76630027159796) (.empty))) (.node (.node
  (.leaf 128373315404500) (.empty)) (.node (.leaf 41010347092132) (.empty)))) (.node (.node (.node
  (.leaf 56588858743062) (.leaf 278080905789666)) (.node (.leaf 13075217420510) (.empty))) (.node
  (.node (.leaf 33874792467516) (.empty)) (.node (.leaf 49610357825752) (.empty))))) (.node (.node
  (.node (.node (.leaf 27572425884857) (.leaf 12212656838982927)) (.node (.leaf 17987514520270)
  (.empty))) (.node (.node (.leaf 27359606489726) (.empty)) (.node (.leaf 61649170905457)
  (.empty)))) (.node (.node (.node (.leaf 67723589898656) (.leaf 517588113824054)) (.node (.leaf
  20067509500332) (.empty))) (.node (.node (.leaf 85910064288502) (.empty)) (.node (.leaf
  68050898845780) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 28112672256706) (.leaf
  68880637325606)) (.node (.leaf 95872696206364) (.empty))) (.node (.node (.leaf 339706270468678)
  (.empty)) (.node (.leaf 70546166929129) (.empty)))) (.node (.node (.node (.leaf 34223779780864)
  (.leaf 658295055081212)) (.node (.leaf 27868448827212) (.empty))) (.node (.node (.leaf
  157421334199318) (.empty)) (.node (.leaf 24816740970622) (.empty))))) (.node (.node (.node
  (.node (.leaf 88674303054618) (.leaf 774448700212239)) (.node (.leaf 7686171458330) (.empty)))
  (.node (.node (.leaf 38538369923141) (.empty)) (.node (.leaf 122269733881216) (.empty)))) (.node
  (.node (.node (.leaf 59859708332998) (.empty)) (.node (.leaf 9843077539300) (.empty))) (.node
  (.node (.leaf 63634035615168) (.empty)) (.node (.leaf 50215699967466) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 58806089397150) (.leaf 17738255717349)) (.node (.leaf
  38085721435199) (.empty))) (.node (.node (.leaf 83198620325731) (.empty)) (.node (.leaf
  196511608667424) (.empty)))) (.node (.node (.node (.leaf 79875555742905) (.leaf 45393832193361))
  (.node (.leaf 36313908459418) (.empty))) (.node (.node (.leaf 956333248104011) (.empty)) (.node
  (.leaf 58361685563950) (.empty))))) (.node (.node (.node (.node (.leaf 59962498768774) (.leaf
  82628091013158)) (.node (.leaf 20213029062650) (.empty))) (.node (.node (.leaf 15855144475459)
  (.empty)) (.node (.leaf 79604471421954) (.empty)))) (.node (.node (.node (.leaf 21104637333187)
  (.empty)) (.node (.leaf 207690385307517) (.empty))) (.node (.node (.leaf 34502865216628)
  (.empty)) (.node (.leaf 62284132890566) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  19592551197450) (.leaf 25514382313367)) (.node (.leaf 10410088445636) (.empty))) (.node (.node
  (.leaf 24037547099265) (.empty)) (.node (.leaf 231092392650831) (.empty)))) (.node (.node (.node
  (.leaf 59814109638462) (.leaf 90974182914534)) (.node (.leaf 515681848050914) (.empty))) (.node
  (.node (.leaf 60632741659252) (.empty)) (.node (.leaf 84312376708791) (.empty))))) (.node (.node
  (.node (.node (.leaf 39857097583993) (.leaf 111821738915338)) (.node (.leaf 18861176284016)
  (.empty))) (.node (.node (.leaf 159114053313012) (.empty)) (.node (.leaf 39756532173552)
  (.empty)))) (.node (.node (.node (.leaf 51084532233405) (.empty)) (.node (.leaf 29857813908917)
  (.empty))) (.node (.node (.leaf 285481870892597) (.empty)) (.node (.leaf 40633932442684)
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 559245676434457) (.leaf
  21522595125894)) (.node (.leaf 32556203619882) (.empty))) (.node (.node (.leaf 59420037626491)
  (.empty)) (.node (.leaf 11418102523380) (.empty)))) (.node (.node (.node (.leaf 152304716430106)
  (.leaf 89709344305605)) (.node (.leaf 60075124695215) (.empty))) (.node (.node (.leaf
  92358062229395) (.empty)) (.node (.leaf 241303156845415) (.empty))))) (.node (.node (.node
  (.node (.leaf 133516395267951) (.leaf 75298965696011)) (.node (.leaf 26236933544448) (.empty)))
  (.node (.node (.leaf 109266730852412) (.empty)) (.node (.leaf 92867863331536) (.empty)))) (.node
  (.node (.node (.leaf 41951138374445) (.leaf 3165184606674681)) (.node (.leaf 38149286352396)
  (.empty))) (.node (.node (.leaf 17714193947400) (.empty)) (.node (.leaf 53997924933132)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 4151569007123925) (.leaf
  24597240530186)) (.node (.leaf 21492109091637) (.empty))) (.node (.node (.leaf 54233221647499)
  (.empty)) (.node (.leaf 79278850858281) (.empty)))) (.node (.node (.node (.leaf 12686398391318)
  (.leaf 256967136967854)) (.node (.leaf 33390219895700) (.empty))) (.node (.node (.leaf
  22081082856813) (.empty)) (.node (.leaf 1010189484989831) (.empty))))) (.node (.node (.node
  (.node (.leaf 28580384390043) (.leaf 95130769363206)) (.node (.leaf 34069285156928) (.empty)))
  (.node (.node (.leaf 446376199906786) (.empty)) (.node (.leaf 144649765779351) (.empty))))
  (.node (.node (.node (.leaf 23196062473638) (.empty)) (.node (.leaf 78664359553217) (.empty)))
  (.node (.node (.leaf 23119834584869) (.empty)) (.node (.leaf 58948996463455) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.leaf 192769500296217) (.leaf 40198186884762)) (.node
  (.leaf 125171213501176) (.empty))) (.node (.node (.leaf 48416898905894) (.empty)) (.node (.leaf
  125177858219980) (.empty)))) (.node (.node (.node (.leaf 17693523211060) (.leaf
  161301317823805)) (.node (.leaf 42456112416307) (.empty))) (.node (.node (.leaf 593075302834040)
  (.empty)) (.node (.leaf 69432698305227) (.empty))))) (.node (.node (.node (.node (.leaf
  58474066486786) (.leaf 49370548172346)) (.node (.leaf 9336062010762) (.empty))) (.node (.node
  (.leaf 35003277586511) (.empty)) (.node (.leaf 60445520415373) (.empty)))) (.node (.node (.node
  (.leaf 19434111814107) (.empty)) (.node (.leaf 61201715611112) (.empty))) (.node (.node (.leaf
  62085122712950) (.empty)) (.node (.leaf 22627092040204) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 140192067996471) (.leaf 70255770371799)) (.node (.leaf 23146822258045)
  (.empty))) (.node (.node (.leaf 120350728956301) (.empty)) (.node (.leaf 82935187654329)
  (.empty)))) (.node (.node (.node (.leaf 38201392673042) (.leaf 106371701319943)) (.node (.leaf
  13722278642504) (.empty))) (.node (.node (.leaf 549793844391630) (.empty)) (.node (.leaf
  258280156714161) (.empty))))) (.node (.node (.node (.node (.leaf 41877535252294) (.leaf
  160000634996950)) (.node (.leaf 241288771827120) (.empty))) (.node (.node (.leaf 51147017281353)
  (.empty)) (.node (.leaf 20200699444318) (.empty)))) (.node (.node (.node (.leaf 26242748657599)
  (.empty)) (.node (.leaf 29726273332362) (.empty))) (.node (.node (.leaf 115934187473716)
  (.empty)) (.node (.leaf 33741888997090) (.empty)))))))))

/-- Certificate definition `mergedSub00_7`. -/
def mergedSub00_7 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 368223269687399) (.leaf
  37689155402234)) (.node (.leaf 92570227170855) (.empty))) (.node (.node (.leaf 30560994718980)
  (.empty)) (.node (.leaf 23669094974769) (.empty)))) (.node (.node (.node (.leaf 286612344900600)
  (.leaf 69638538156590)) (.node (.leaf 22539155312151) (.empty))) (.node (.node (.leaf
  52952473726965) (.empty)) (.node (.leaf 42854573668044) (.empty))))) (.node (.node (.node (.node
  (.leaf 214930751876551) (.leaf 81219280047776)) (.node (.leaf 12819357364554) (.empty))) (.node
  (.node (.leaf 76902866839128) (.empty)) (.node (.leaf 104440223349252) (.empty)))) (.node (.node
  (.node (.leaf 13278108552148) (.leaf 1838883647600328)) (.node (.leaf 24394640067516) (.empty)))
  (.node (.node (.leaf 58914758274738) (.empty)) (.node (.leaf 222266247655362) (.empty))))))
  (.node (.node (.node (.node (.node (.leaf 116236989467914) (.leaf 56593080071165)) (.node (.leaf
  284805686344959) (.empty))) (.node (.node (.leaf 29952434839846) (.empty)) (.node (.leaf
  47179302549864) (.empty)))) (.node (.node (.node (.leaf 24841595735769) (.leaf 187156701385974))
  (.node (.leaf 23551155805130) (.empty))) (.node (.node (.leaf 149322902229386) (.empty)) (.node
  (.leaf 490518174586647) (.empty))))) (.node (.node (.node (.node (.leaf 115931671407862) (.leaf
  286152175214684)) (.node (.leaf 8969238344963) (.empty))) (.node (.node (.leaf 44650312860802)
  (.empty)) (.node (.leaf 48320664747073) (.empty)))) (.node (.node (.node (.leaf 53324399302372)
  (.empty)) (.node (.leaf 31182241172611) (.empty))) (.node (.node (.leaf 23624541069236)
  (.empty)) (.node (.leaf 249826057891413) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 44098990407207) (.leaf 29462018637290)) (.node (.leaf 1321174506200039) (.empty)))
  (.node (.node (.leaf 213526227714135) (.empty)) (.node (.leaf 49001799207180) (.empty)))) (.node
  (.node (.node (.leaf 22018304033028) (.leaf 33253096288986)) (.node (.leaf 7170132275631)
  (.empty))) (.node (.node (.leaf 59192387603815) (.empty)) (.node (.leaf 54861250487630)
  (.empty))))) (.node (.node (.node (.node (.leaf 64226750460294) (.leaf 410950544261529)) (.node
  (.leaf 20341655645928) (.empty))) (.node (.node (.leaf 25718407695178) (.empty)) (.node (.leaf
  196596946217394) (.empty)))) (.node (.node (.node (.leaf 107252427667607) (.empty)) (.node
  (.leaf 37611770067263) (.empty))) (.node (.node (.leaf 22401039793198) (.empty)) (.node (.leaf
  41940319257168) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 22609115096219) (.leaf
  44733827616675)) (.node (.leaf 79697038931571) (.empty))) (.node (.node (.leaf 80593653307286)
  (.empty)) (.node (.leaf 965576618958623) (.empty)))) (.node (.node (.node (.leaf 25836550392017)
  (.leaf 216008724743053)) (.node (.leaf 29032947811209) (.empty))) (.node (.node (.leaf
  101069505512479) (.empty)) (.node (.leaf 65751350017092) (.empty))))) (.node (.node (.node
  (.node (.leaf 13416592006355) (.leaf 1215832911241728)) (.node (.leaf 36243825933197) (.empty)))
  (.node (.node (.leaf 108877418934533) (.empty)) (.node (.leaf 28763660634448) (.empty)))) (.node
  (.node (.node (.leaf 84549882342339) (.empty)) (.node (.leaf 22502265824239) (.empty))) (.node
  (.node (.leaf 282484708446496) (.empty)) (.node (.leaf 31124312299948) (.empty)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf 73186180007142) (.leaf 32550646402504)) (.node
  (.leaf 25480345018372) (.empty))) (.node (.node (.leaf 20660611977526) (.empty)) (.node (.leaf
  454253730677070) (.empty)))) (.node (.node (.node (.leaf 90490544706970) (.leaf 89630176676315))
  (.node (.leaf 36070516289098) (.empty))) (.node (.node (.leaf 213032849872193) (.empty)) (.node
  (.leaf 43297555521642) (.empty))))) (.node (.node (.node (.node (.leaf 67340890736316) (.leaf
  72536691530498)) (.node (.leaf 36467818407510) (.empty))) (.node (.node (.leaf 37862798309058)
  (.empty)) (.node (.leaf 64552097457400) (.empty)))) (.node (.node (.node (.leaf 69307702277063)
  (.leaf 520235733094662)) (.node (.leaf 60993294792189) (.empty))) (.node (.node (.leaf
  63866876921256) (.empty)) (.node (.leaf 233082562490386) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 51155694827760) (.leaf 32565657204120)) (.node (.leaf 28809371381559)
  (.empty))) (.node (.node (.leaf 24086337797870) (.empty)) (.node (.leaf 77420830110503)
  (.empty)))) (.node (.node (.node (.leaf 61012384687543) (.leaf 293975317075167)) (.node (.leaf
  735533298772226) (.empty))) (.node (.node (.leaf 124551629722535) (.empty)) (.node (.leaf
  32568005879586) (.empty))))) (.node (.node (.node (.node (.leaf 47619408044874) (.leaf
  50685139076254)) (.node (.leaf 6551549505580) (.empty))) (.node (.node (.leaf 73691660256389)
  (.empty)) (.node (.leaf 29116283267105) (.empty)))) (.node (.node (.node (.leaf 7911415336667)
  (.empty)) (.node (.leaf 72759496309697) (.empty))) (.node (.node (.leaf 47786818222210)
  (.empty)) (.node (.leaf 145788042382604) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.leaf 95464637487799) (.leaf 31986865729131)) (.node (.leaf 49895449930888) (.empty)))
  (.node (.node (.leaf 963605268941603) (.empty)) (.node (.leaf 17623959866260) (.empty)))) (.node
  (.node (.node (.leaf 16635469554716) (.leaf 738973813369955)) (.node (.leaf 19101213111156)
  (.empty))) (.node (.node (.leaf 1096495627375585) (.empty)) (.node (.leaf 84065196003876)
  (.empty))))) (.node (.node (.node (.node (.leaf 297351210854181) (.leaf 54039774097323)) (.node
  (.leaf 28133726787382) (.empty))) (.node (.node (.leaf 61546484086935) (.empty)) (.node (.leaf
  82370275226063) (.empty)))) (.node (.node (.node (.leaf 13153954980529) (.empty)) (.node (.leaf
  76023016342948) (.empty))) (.node (.node (.leaf 33340118074043) (.empty)) (.node (.leaf
  173389734431437) (.empty)))))) (.node (.node (.node (.node (.node (.leaf 84750406597286) (.leaf
  108951298305591)) (.node (.leaf 31659626048143) (.empty))) (.node (.node (.leaf 456306908838706)
  (.empty)) (.node (.leaf 72140731751694) (.empty)))) (.node (.node (.node (.leaf 19331673893483)
  (.leaf 557084903612243)) (.node (.leaf 21596272731739) (.empty))) (.node (.node (.leaf
  41952557836524) (.empty)) (.node (.leaf 681911751999467) (.empty))))) (.node (.node (.node
  (.node (.leaf 47174158560952) (.leaf 236993598458908)) (.node (.leaf 128976866129396) (.empty)))
  (.node (.node (.leaf 559520145162203) (.empty)) (.node (.leaf 55054879595803) (.empty)))) (.node
  (.node (.node (.leaf 25287741567527) (.empty)) (.node (.leaf 14160253311766) (.empty))) (.node
  (.node (.leaf 21516484361117) (.empty)) (.node (.leaf 18896722892334) (.empty))))))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.leaf 219527105238581) (.leaf 69964651074816))
  (.node (.leaf 41405135651950) (.empty))) (.node (.node (.leaf 115218840671244) (.empty)) (.node
  (.leaf 49921216596245) (.empty)))) (.node (.node (.node (.leaf 548132560273303) (.leaf
  33046148904356)) (.node (.leaf 21246761441087) (.empty))) (.node (.node (.leaf 228216322725084)
  (.empty)) (.node (.leaf 31166752207248) (.empty))))) (.node (.node (.node (.node (.leaf
  19549267941642) (.leaf 184226244650020)) (.node (.leaf 11469396099454) (.empty))) (.node (.node
  (.leaf 29610672150859) (.empty)) (.node (.leaf 62647181390133) (.empty)))) (.node (.node (.node
  (.leaf 9301392081353) (.leaf 386814265135368)) (.node (.leaf 19864741608306) (.empty))) (.node
  (.node (.leaf 4428583572641818) (.empty)) (.node (.leaf 103079283466378) (.empty)))))) (.node
  (.node (.node (.node (.node (.leaf 28157832039398) (.leaf 81917900658058)) (.node (.leaf
  32567821977778) (.empty))) (.node (.node (.leaf 21056151168940) (.empty)) (.node (.leaf
  28093942329202) (.empty)))) (.node (.node (.node (.leaf 100985992116101) (.leaf
  169907283184312)) (.node (.leaf 115868530960279) (.empty))) (.node (.node (.leaf
  779685823891824) (.empty)) (.node (.leaf 20034538784503) (.empty))))) (.node (.node (.node
  (.node (.leaf 55950656899180) (.leaf 144548728431810)) (.node (.leaf 11396123121839) (.empty)))
  (.node (.node (.leaf 69705369459924) (.empty)) (.node (.leaf 45591901250913) (.empty)))) (.node
  (.node (.node (.leaf 32849551655861) (.empty)) (.node (.leaf 26486646455781) (.empty))) (.node
  (.node (.leaf 45428636545616) (.empty)) (.node (.leaf 99438261894248) (.empty))))))) (.node
  (.node (.node (.node (.node (.node (.leaf 381407686799262) (.leaf 190464396437826)) (.node
  (.leaf 81537008960052) (.empty))) (.node (.node (.leaf 123941776380617) (.empty)) (.node (.leaf
  43609528281141) (.empty)))) (.node (.node (.node (.leaf 130276970552536) (.leaf
  164722695662805)) (.node (.leaf 17490543134333) (.empty))) (.node (.node (.leaf 217390728590208)
  (.empty)) (.node (.leaf 54007587671944) (.empty))))) (.node (.node (.node (.node (.leaf
  56457747486195) (.leaf 87194455580363)) (.node (.leaf 11728524968376) (.empty))) (.node (.node
  (.leaf 21623446889408) (.empty)) (.node (.leaf 856198496056144) (.empty)))) (.node (.node (.node
  (.leaf 12476734016850) (.empty)) (.node (.leaf 44244500566540) (.empty))) (.node (.node (.leaf
  14797227772804) (.empty)) (.node (.leaf 23857082338830) (.empty)))))) (.node (.node (.node
  (.node (.node (.leaf 63726057401772) (.leaf 70493145049253)) (.node (.leaf 47780667451025)
  (.empty))) (.node (.node (.leaf 63284885046433) (.empty)) (.node (.leaf 971935738823238)
  (.empty)))) (.node (.node (.node (.leaf 61529855630377) (.leaf 64439396378784)) (.node (.leaf
  40189966391925) (.empty))) (.node (.node (.leaf 58074057541289) (.empty)) (.node (.leaf
  128329886279986) (.empty))))) (.node (.node (.node (.node (.leaf 15732178590934) (.leaf
  368682646363227)) (.node (.leaf 15902542993125) (.empty))) (.node (.node (.leaf 70770532683299)
  (.empty)) (.node (.leaf 85703033510424) (.empty)))) (.node (.node (.node (.leaf 41437605253376)
  (.empty)) (.node (.leaf 84831730327363) (.empty))) (.node (.node (.leaf 23622570474893)
  (.empty)) (.node (.leaf 20505693120353) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 185311561715047) (.leaf 87164281185976)) (.node (.leaf 52937148985237)
  (.empty))) (.node (.node (.leaf 81058507470848) (.empty)) (.node (.leaf 43807037732655)
  (.empty)))) (.node (.node (.node (.leaf 25526400799200) (.leaf 38579979821363)) (.node (.leaf
  10737477098006) (.empty))) (.node (.node (.leaf 372807600577570) (.empty)) (.node (.leaf
  621514655418904) (.empty))))) (.node (.node (.node (.node (.leaf 17619961162556) (.leaf
  1005365145731466)) (.node (.leaf 20284594899020) (.empty))) (.node (.node (.leaf 22944600124839)
  (.empty)) (.node (.leaf 49559961734683) (.empty)))) (.node (.node (.node (.leaf 147561540734743)
  (.empty)) (.node (.leaf 18548418609371) (.empty))) (.node (.node (.leaf 32862615823151)
  (.empty)) (.node (.leaf 42661544800123) (.empty)))))) (.node (.node (.node (.node (.node (.leaf
  44627404039492) (.leaf 99041404411402)) (.node (.leaf 10876702725707) (.empty))) (.node (.node
  (.leaf 151971035369738) (.empty)) (.node (.leaf 276270147656763) (.empty)))) (.node (.node
  (.node (.leaf 69832645536200) (.leaf 516315432078402)) (.node (.leaf 42345813934283) (.empty)))
  (.node (.node (.leaf 32642342778081) (.empty)) (.node (.leaf 82527521341223) (.empty))))) (.node
  (.node (.node (.node (.leaf 51392116298380) (.leaf 384553650769283)) (.node (.leaf
  11956915283088) (.empty))) (.node (.node (.leaf 170565923250724) (.empty)) (.node (.leaf
  52243393976761) (.empty)))) (.node (.node (.node (.leaf 97043335230464) (.empty)) (.node (.leaf
  70912527828794) (.empty))) (.node (.node (.leaf 39204328572040) (.empty)) (.node (.leaf
  56162533815232) (.empty))))))) (.node (.node (.node (.node (.node (.node (.leaf 221806400878234)
  (.leaf 25212120153521)) (.node (.leaf 114840327249252) (.empty))) (.node (.node (.leaf
  60929303917210) (.empty)) (.node (.leaf 151157592687062) (.empty)))) (.node (.node (.node (.leaf
  12679510186242) (.leaf 397115112469461)) (.node (.leaf 94803577230662) (.empty))) (.node (.node
  (.leaf 119760857838083) (.empty)) (.node (.leaf 176390245379894) (.empty))))) (.node (.node
  (.node (.node (.leaf 64514150283563) (.leaf 31912078067228)) (.node (.leaf 683244684286049)
  (.empty))) (.node (.node (.leaf 24580627647118) (.empty)) (.node (.leaf 44263440989613)
  (.empty)))) (.node (.node (.node (.leaf 24118742412793) (.empty)) (.node (.leaf 24385981648043)
  (.empty))) (.node (.node (.leaf 16121935497097) (.empty)) (.node (.leaf 44438397448501)
  (.empty)))))) (.node (.node (.node (.node (.node (.leaf 59693975383963) (.leaf 40155128844933))
  (.node (.leaf 31600738222701) (.empty))) (.node (.node (.leaf 125782911178280) (.empty)) (.node
  (.leaf 129231223837473) (.empty)))) (.node (.node (.node (.leaf 57517254147363) (.leaf
  1585104237301190)) (.node (.leaf 30134951512458) (.empty))) (.node (.node (.leaf 39535393414343)
  (.empty)) (.node (.leaf 231869956862641) (.empty))))) (.node (.node (.node (.node (.leaf
  27434574733339) (.leaf 53472031823464)) (.node (.leaf 143831796162184) (.empty))) (.node (.node
  (.leaf 112095400650523) (.empty)) (.node (.leaf 97638025520872) (.empty)))) (.node (.node (.node
  (.leaf 10587105860153) (.empty)) (.node (.leaf 8828937841866) (.empty))) (.node (.node (.leaf
  36396484212428) (.empty)) (.node (.leaf 25561420236751) (.empty)))))))))

/-- Certificate definition `mergedTree00`. -/
def mergedTree00 : NatTree :=
  .node
    (.node (.node mergedSub00_0 mergedSub00_1) (.node mergedSub00_2 mergedSub00_3))
    (.node (.node mergedSub00_4 mergedSub00_5) (.node mergedSub00_6 mergedSub00_7))

theorem mergedTree00_def :
    mergedTree00 =
      .node
        (.node (.node mergedSub00_0 mergedSub00_1) (.node mergedSub00_2 mergedSub00_3))
        (.node (.node mergedSub00_4 mergedSub00_5) (.node mergedSub00_6 mergedSub00_7)) := rfl

end Papers.arxiv_2110_07264
