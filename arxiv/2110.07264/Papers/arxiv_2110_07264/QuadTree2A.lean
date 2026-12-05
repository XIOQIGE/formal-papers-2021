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
# Precomputed 15-slice sum tree 2 (part A)
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `quadSub2_0`. -/
def quadSub2_0 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  23021766763822) (.empty))) (.node (.node (.leaf 12627258995990) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 73246648712548)) (.node (.leaf 106383523505193)
  (.empty))) (.node (.node (.leaf 256773900136594) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 81558865433624) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 31565234452787)) (.empty)) (.node (.node (.leaf 279037123187162) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 61754117928688)) (.node (.leaf
  64914976518577) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 23279638892134)) (.empty)) (.node (.node (.leaf 114469279827793) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 232597786028493)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 34972033900429) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 55663014208595)) (.node (.leaf 17032988819643)
  (.empty))) (.node (.node (.leaf 226674033907125) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 16726873253736) (.empty))) (.empty)) (.node (.node (.node (.leaf
  14861355397346) (.empty)) (.empty)) (.node (.node (.leaf 213451326810766) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 40160666900493))
  (.empty)) (.node (.node (.leaf 82208829253422) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 279631893746929)) (.node (.leaf 12499703831087) (.empty))) (.node
  (.node (.leaf 16807093271620) (.empty)) (.empty))) (.node (.node (.node (.leaf 7901355850358)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  50775478234790)) (.node (.leaf 28667145736023) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 16647826433061) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.leaf 21841197653591) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 394200870796512)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 322916377483796)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 104638148660305)) (.node (.leaf 77784410566237) (.empty))) (.node (.node
  (.leaf 30305011945111) (.empty)) (.empty))) (.node (.node (.node (.leaf 46191089242175)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 10522605370606)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 179728905587598) (.empty)) (.empty)) (.node
  (.node (.leaf 62050002787798) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 29485186220752)) (.node (.leaf 163506219682704) (.empty)))
  (.node (.node (.leaf 19086501344172) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 103444968197575)) (.node (.leaf 12744666322865) (.empty))) (.node (.node (.leaf
  268132650816823) (.empty)) (.empty))) (.node (.node (.node (.leaf 20653790554070) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 44204715403266)) (.node
  (.leaf 106965271075704) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 657385716870169)) (.node (.leaf 29314853400826) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 79976945474442)) (.node (.leaf
  191796452526145) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  159012193521262)) (.empty)) (.empty)) (.node (.node (.node (.leaf 76289799246994) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 33007581337546)) (.node
  (.leaf 11181044396997) (.empty))) (.node (.node (.leaf 32103006896333) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 67972507381743) (.empty))) (.empty))
  (.node (.node (.node (.leaf 120621753527304) (.empty)) (.empty)) (.node (.node (.leaf
  200962792832217) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 97455805661676)) (.empty)) (.node (.node (.leaf 31402538458751) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 117318462977750)) (.empty))
  (.node (.node (.leaf 26070670594816) (.empty)) (.empty))) (.node (.node (.node (.leaf
  19895290881062) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 55980770446415)) (.node (.leaf 75046011449465) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 6498524187054) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 14692585046111) (.empty)) (.empty)) (.node (.node (.leaf 13740127728068) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 32487623544267))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 154339652834804))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  46533352519959)) (.node (.leaf 157644721232803) (.empty))) (.node (.node (.leaf 84167613553147)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 12962006444886) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 37213119724317) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 86870715384318) (.empty)) (.empty)) (.node (.node (.leaf 22891316522839) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  66043044702816)) (.node (.leaf 88631352226358) (.empty))) (.node (.node (.leaf 93414573393202)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 422583166187100))
  (.node (.leaf 22929534632986) (.empty))) (.node (.node (.leaf 31587449717542) (.empty))
  (.empty))) (.node (.node (.node (.leaf 82087324586390) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 431801310897748)) (.empty)) (.node (.node (.leaf
  74074816294855) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  70594795144156)) (.node (.leaf 37809283835610) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 29294469153403)) (.node (.leaf 54665146128496)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 55201579426875))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 44314236130832) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 34858139299180)) (.node (.leaf
  82253449045593) (.empty))) (.node (.node (.leaf 119577067284845) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 66189124064305) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 26543918045804) (.empty)) (.empty)) (.node (.node (.leaf 25026150865847) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 37532653405797))
  (.empty)) (.node (.node (.leaf 57988826648416) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 441871879139276)) (.node (.leaf 17675749313433) (.empty))) (.node
  (.node (.leaf 21266097780838) (.empty)) (.empty))) (.node (.node (.node (.leaf 20828896983460)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  32086778327122)) (.node (.leaf 53045837869584) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 17244321109898) (.empty))) (.empty)) (.node (.node (.node (.leaf
  20897317308277) (.empty)) (.empty)) (.node (.node (.leaf 17712004975774) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 25045957709253)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 182222617058625)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 58430893566272)) (.node (.leaf
  45638861610830) (.empty))) (.node (.node (.leaf 191312170312383) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 33831222954284) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 27134754769157) (.empty))) (.empty)) (.node (.node (.node (.leaf
  51166495313164) (.empty)) (.empty)) (.node (.node (.leaf 135315698548440) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  21844509097831)) (.empty)) (.node (.node (.leaf 61455609461355) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 1101242015591890)) (.empty)) (.node (.node (.leaf
  17245298189177) (.empty)) (.empty))) (.node (.node (.node (.leaf 23056785969678) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 105282866782694))
  (.node (.leaf 342317458460148) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 174742395064380)) (.node (.leaf 14177825314138) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.leaf 651765274067215) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 29228354204458)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 106290791028157)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 52092705546178)) (.node (.leaf 12605240888982)
  (.empty))) (.node (.node (.leaf 36655076087321) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 67031869293700) (.empty))) (.empty)) (.node (.node (.node (.leaf
  59168620247963) (.empty)) (.empty)) (.node (.node (.leaf 62011680722866) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 19654804929749))
  (.empty)) (.node (.node (.leaf 369193332594328) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 105042015253108)) (.empty)) (.node (.node (.leaf 755366405444167)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 16966632144225) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 41011800669115)) (.node (.leaf
  55332778767490) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  18801309973828) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 13985295583274)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  48751339353897)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  29344708189779)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 39501754398375)) (.node (.leaf 52426169107800) (.empty))) (.node (.node (.leaf
  83651292033964) (.empty)) (.empty))) (.node (.node (.node (.leaf 80766775236160) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 14301179164311) (.empty))
  (.empty)) (.node (.node (.leaf 27125890750697) (.empty)) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf 136417138317812) (.empty)))
  (.node (.node (.leaf 55591626309439) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 82885511116306)) (.node (.leaf 721944979022124) (.empty))) (.node (.node (.leaf
  34080784171862) (.empty)) (.empty))) (.node (.node (.node (.leaf 15399123799833) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 16338882257544))
  (.empty)) (.node (.node (.leaf 178873197269801) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 93604667357265)) (.node (.leaf 27011459358649) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 17152962787032))
  (.empty)) (.node (.node (.leaf 551987307073808) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 84851633843690)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  22692024570455) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 83916500060133)) (.node (.leaf 19034714338449) (.empty))) (.node (.node (.leaf
  103751843123007) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  6747785202706) (.empty))) (.empty)) (.node (.node (.node (.leaf 14380392469667) (.empty))
  (.empty)) (.node (.node (.leaf 30020985394713) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 96297123475988)) (.empty)) (.node (.node (.leaf
  34657207541350) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  298324134593198)) (.node (.leaf 13360276828121) (.empty))) (.node (.node (.leaf 393278185138528)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 9103807632640) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 23454714978638)) (.node (.leaf
  27541504280013) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  34954794067744) (.empty))) (.empty)) (.node (.node (.node (.leaf 25330219223865) (.empty))
  (.empty)) (.node (.node (.leaf 36002985095989) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 209227871713150)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 55063216011766)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 59534091489075)) (.node (.leaf 15024073742683)
  (.empty))) (.node (.node (.leaf 45364438001068) (.empty)) (.empty))) (.node (.node (.node (.leaf
  61654909454456) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  17256877467578) (.empty))) (.empty)) (.node (.node (.node (.leaf 11319123066322) (.empty))
  (.empty)) (.node (.node (.leaf 134472787898100) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 21968027214101)) (.empty)) (.node (.node
  (.leaf 28961238500482) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 431873109482714)) (.empty)) (.node (.node (.leaf 57554668537128) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 46630411507793) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 29770133857440)) (.node (.leaf 247727846789461) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 446598112035240)) (.node (.leaf
  24205669687902) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 44783128087775)) (.node (.leaf 93827666399528) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 264455032576264)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.leaf 45091011956868)) (.node (.leaf 9231577513296)
  (.empty))) (.node (.node (.leaf 43772317441316) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 17737562898687) (.empty))) (.empty)) (.node (.node (.node (.leaf
  21317866688821) (.empty)) (.empty)) (.node (.node (.leaf 425083728152615) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 13828943208758))
  (.empty)) (.node (.node (.leaf 26674514906898) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 146356250546010)) (.empty)) (.node (.node (.leaf 94177538252018)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 34328780673978) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 18576609521752)) (.node (.leaf
  65645348480531) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  56655715228411) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 28516796118987)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  206421534074943)) (.empty)) (.node (.node (.leaf 118557794501675) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 323821220359590)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.leaf 165344420848379)) (.node (.leaf
  11124844220500) (.empty))) (.node (.node (.leaf 48792818174481) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 194820650125890) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 137530962358288) (.empty))) (.empty)) (.node (.node (.node (.leaf
  421403544872169) (.empty)) (.empty)) (.node (.node (.leaf 31070022466365) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  23574890059749)) (.node (.leaf 72282523029481) (.empty))) (.node (.node (.leaf 21399767828564)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 99467776821020))
  (.node (.leaf 12401415535023) (.empty))) (.node (.node (.leaf 37639870372499) (.empty))
  (.empty))) (.node (.node (.node (.leaf 8297036231179) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 23880846396717)) (.node (.leaf 524651634177584)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 177755214775452))
  (.node (.leaf 19082804929136) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 78970128730074)) (.node (.leaf 129767919306322) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 698158176998971)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 31918849465471) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 29547759619964)) (.node (.leaf 48883297198040)
  (.empty))) (.node (.node (.leaf 181417721280780) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 12439156710280) (.empty))) (.empty)) (.node (.node (.node (.leaf
  826916130244403) (.empty)) (.empty)) (.node (.node (.leaf 26534474446774) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 58960268329800))
  (.empty)) (.node (.node (.leaf 30286025245363) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 238903722200050)) (.node (.leaf 21378537739649) (.empty))) (.node
  (.node (.leaf 43469898364402) (.empty)) (.empty))) (.node (.node (.node (.leaf 41712249460726)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  51446484288714)) (.node (.leaf 31566269755774) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 7504722096434) (.empty))) (.empty)) (.node (.node (.node (.leaf
  15731050119977) (.empty)) (.empty)) (.node (.node (.leaf 325016321688831) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 26318204546926))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 55368756772975))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  91524000717404)) (.node (.leaf 9981740219924) (.empty))) (.node (.node (.leaf 189825128636627)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 21409216914106) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 50114045956513) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 16920405100344) (.empty)) (.empty)) (.node (.node (.leaf 35158525941851) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  109613765679111)) (.empty)) (.node (.node (.leaf 72653061242430) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 445742276016414)) (.empty)) (.node (.node (.leaf
  35000047247407) (.empty)) (.empty))) (.node (.node (.node (.leaf 68952172192153) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 1083678940376390))
  (.node (.leaf 24490945070040) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 115653574202873)) (.node (.leaf 29069298080248) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.leaf 78941466937742) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 46868271297066)) (.node (.leaf 80757089805321) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 37251433736051)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 29963067868702)) (.node
  (.leaf 379789110707236) (.empty))) (.node (.node (.leaf 41029607405494) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 169046377641758) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 160985642243576) (.empty))) (.empty)) (.node (.node (.node (.leaf
  12687194529176) (.empty)) (.empty)) (.node (.node (.leaf 36781891308962) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 18845232334833))
  (.empty)) (.node (.node (.leaf 264720958070635) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 185217905170814)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  28988976134308) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 39269335130264)) (.node (.leaf 25901184475704) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 37650091874110) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 46482601348668) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 15446922200233)) (.empty)) (.node (.node (.leaf 137199716616944) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 46608121561768)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 49909247954761)) (.node
  (.leaf 18715652929217) (.empty))) (.node (.node (.leaf 558275237841377) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 21564795980162) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.leaf 10474526161725) (.empty)) (.empty)) (.node (.node (.leaf
  31575855064357) (.empty)) (.empty))))))))))

/-- Certificate definition `quadSub2_1`. -/
def quadSub2_1 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  56325005194094) (.empty))) (.node (.node (.leaf 90695683285725) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 161639136109136)) (.node (.leaf 73910125082851)
  (.empty))) (.node (.node (.leaf 356728976127504) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 45024277184443) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 27240057164916)) (.empty)) (.node (.node (.leaf 1893074072427497) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 344957824554287)) (.node (.leaf
  91783303861477) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 38841949347732)) (.empty)) (.node (.node (.leaf 301432327762571) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 92797057674777)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 10684859533172) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 32026902493245)) (.node (.leaf 27238419299115)
  (.empty))) (.node (.node (.leaf 126926084422925) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 10825757095042) (.empty))) (.empty)) (.node (.node (.node (.leaf
  14927160150620) (.empty)) (.empty)) (.node (.node (.leaf 62478667957783) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  124529348494267)) (.empty)) (.node (.node (.leaf 31721018683902) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 304383185751299)) (.node (.leaf 6720202774030)
  (.empty))) (.node (.node (.leaf 58500495440330) (.empty)) (.empty))) (.node (.node (.node (.leaf
  7958379632405) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 27051975499946)) (.node (.leaf 18864716539674) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 58553610168770) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 31449850923599) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 82921821266994)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 134553676457331)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 42496693076057)) (.node (.leaf 22475105106868) (.empty))) (.node (.node
  (.leaf 28246254307831) (.empty)) (.empty))) (.node (.node (.node (.leaf 157575183244069)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 15625405135992)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 35925489932893) (.empty)) (.empty)) (.node
  (.node (.leaf 325168205046134) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 15572228278808)) (.empty)) (.node (.node (.leaf
  12163785930437) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  196676774539394)) (.node (.leaf 83726650215978) (.empty))) (.node (.node (.leaf 48890014489509)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 14731824124774) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 39349807800698)) (.node (.leaf
  75247792199736) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  184205098501208)) (.node (.leaf 123135582119050) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 199275334237228)) (.node (.leaf 42467141241850)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 621698180827281))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 790984493532392) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 96624534227723)) (.node (.leaf 9367524890365)
  (.empty))) (.node (.node (.leaf 51024501915900) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 47875531251335) (.empty))) (.empty)) (.node (.node (.node (.leaf
  36148581334734) (.empty)) (.empty)) (.node (.node (.leaf 95666792474867) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 30220273439144))
  (.empty)) (.node (.node (.leaf 35590590653586) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 186804845692821)) (.empty)) (.node (.node (.leaf 53568492542018)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 13577492253900) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 34027594015156)) (.node (.leaf
  104972871640787) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  7635640738989) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 24044260719676)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  76908903193774)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  78402428378633)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 82837715469752)) (.node (.leaf 36279638372670) (.empty))) (.node (.node (.leaf
  31704316128888) (.empty)) (.empty))) (.node (.node (.node (.leaf 19535580360846) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 49272879232883) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 53533849248362) (.empty)) (.empty)) (.node (.node (.leaf
  48648523783012) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 31251457397429)) (.node (.leaf 50682735142114) (.empty))) (.node
  (.node (.leaf 69850184029736) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 87813697632386)) (.node (.leaf 15531059912587) (.empty))) (.node (.node (.leaf
  36350901484137) (.empty)) (.empty))) (.node (.node (.node (.leaf 19508723263116) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 93407382973700))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 82865151191151))
  (.node (.leaf 43376911274895) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 43044940522000)) (.node (.leaf 31970952209182) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 62253339549364)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 18441686621334) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 30208686216828)) (.node (.leaf 28514680579216)
  (.empty))) (.node (.node (.leaf 69400405413505) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 31138451103478) (.empty))) (.empty)) (.node (.node (.node (.leaf
  59779051767170) (.empty)) (.empty)) (.node (.node (.leaf 21347254895135) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29132363786641))
  (.empty)) (.node (.node (.leaf 298859818487160) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 1717491033127075)) (.node (.leaf 8819409282788) (.empty))) (.node
  (.node (.leaf 46576107199183) (.empty)) (.empty))) (.node (.node (.node (.leaf 320407490795066)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  117876480599110)) (.node (.leaf 108817046585367) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 9077368461126) (.empty))) (.empty)) (.node (.node (.node (.leaf
  43965796122480) (.empty)) (.empty)) (.node (.node (.leaf 66491175197277) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 20944968935880)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 121891966509130)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 55221983315069)) (.node (.leaf
  18766646499499) (.empty))) (.node (.node (.leaf 63465934675538) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 15982885988473) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 191324583375368) (.empty))) (.empty)) (.node (.node (.node (.leaf
  42164248468302) (.empty)) (.empty)) (.node (.node (.leaf 50702741275186) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  38723940050634)) (.empty)) (.node (.node (.leaf 23878404980061) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 821628315082457)) (.empty)) (.node (.node (.leaf
  28443480516226) (.empty)) (.empty))) (.node (.node (.node (.leaf 41602943927985) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 145639109496945))
  (.node (.leaf 54750656821053) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 77495861718099)) (.node (.leaf 35552712553998) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.leaf 93209015652516) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 62620094315492)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 64591605267306)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 57040854193338)) (.node (.leaf 23023492179946)
  (.empty))) (.node (.node (.leaf 152429680038900) (.empty)) (.empty))) (.node (.node (.node
  (.leaf 297721096229907) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.leaf 31426418883249) (.empty))) (.empty)) (.node (.node (.node (.leaf 26455271117429)
  (.empty)) (.empty)) (.node (.node (.leaf 88053674207714) (.empty)) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 11605774949617)) (.empty)) (.node (.node
  (.leaf 103304553807905) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 267291202109568)) (.empty)) (.empty)) (.node (.node (.node (.leaf 9188306457908)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  22340239898255)) (.node (.leaf 115147721587562) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 55151207773770) (.empty))) (.empty)) (.node (.node (.node (.leaf
  21011212169956) (.empty)) (.empty)) (.node (.node (.leaf 22039512528231) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 23417653771296)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 44678549024981)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 78351885349020)) (.node (.leaf
  45211419002408) (.empty))) (.node (.node (.leaf 396953999130589) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 22992501496859) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.leaf 11830055214268) (.empty)) (.empty)) (.node (.node (.leaf 17605805549722)
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 20814502291134)) (.node (.leaf 50819518936195) (.empty))) (.node (.node
  (.leaf 32206998299990) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 167012127729531)) (.node (.leaf 51995393243271) (.empty))) (.node (.node (.leaf
  27218150402909) (.empty)) (.empty))) (.node (.node (.node (.leaf 38669381864949) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 56801068944363))
  (.empty)) (.node (.node (.leaf 43989519551566) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 195409113927863)) (.node (.leaf 15602102706763) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 16856019498788))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 67748069161190))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 50893839141233) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 52460341336967)) (.node (.leaf
  62081669898069) (.empty))) (.node (.node (.leaf 71173615585252) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 15828969824642) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 17968592588446) (.empty)) (.empty)) (.node (.node (.leaf 29005476029921) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 57234870605201))
  (.empty)) (.node (.node (.leaf 118708974614241) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 117880822378305)) (.node (.leaf 37265678912973) (.empty))) (.node
  (.node (.leaf 79616969503562) (.empty)) (.empty))) (.node (.node (.node (.leaf 10996180224993)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  33499686388704)) (.node (.leaf 275656940802288) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 269268637415932) (.empty))) (.empty)) (.node (.node (.node (.leaf
  10426965953744) (.empty)) (.empty)) (.node (.node (.leaf 39134783778812) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 309740687381932)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 139251227142974)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 45561092226993)) (.node (.leaf
  37649445758540) (.empty))) (.node (.node (.leaf 65176474097850) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 232366668587740) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 12898504901264) (.empty))) (.empty)) (.node (.node (.node (.leaf
  21230546626317) (.empty)) (.empty)) (.node (.node (.leaf 45738614182751) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  36600106515120)) (.empty)) (.node (.node (.leaf 128373315404500) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 12212656838982927)) (.node (.leaf 17987514520270)
  (.empty))) (.node (.node (.leaf 27359606489726) (.empty)) (.empty))) (.node (.node (.node (.leaf
  67723589898656) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 68880637325606)) (.node (.leaf 95872696206364) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 774448700212239)) (.node (.leaf 7686171458330) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 17738255717349))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 82628091013158))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  25514382313367)) (.node (.leaf 10410088445636) (.empty))) (.node (.node (.leaf 24037547099265)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 18861176284016)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 51084532233405) (.empty)) (.empty)) (.node
  (.node (.leaf 285481870892597) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 21522595125894)) (.empty)) (.node (.node (.leaf 59420037626491)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 75298965696011))
  (.empty)) (.node (.node (.leaf 109266730852412) (.empty)) (.empty))) (.node (.node (.node (.leaf
  41951138374445) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 24597240530186)) (.node (.leaf 21492109091637) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 34069285156928) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 23119834584869) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 40198186884762)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 49370548172346)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 70255770371799)) (.node (.leaf 23146822258045) (.empty))) (.node (.node
  (.leaf 120350728956301) (.empty)) (.empty))) (.node (.node (.node (.leaf 38201392673042)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 241288771827120)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 26242748657599) (.empty)) (.empty)) (.node
  (.node (.leaf 115934187473716) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 37689155402234)) (.node (.leaf 92570227170855)
  (.empty))) (.node (.node (.leaf 30560994718980) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 81219280047776)) (.node (.leaf 12819357364554) (.empty))) (.node
  (.node (.leaf 76902866839128) (.empty)) (.empty))) (.node (.node (.node (.leaf 13278108552148)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  56593080071165)) (.node (.leaf 284805686344959) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 286152175214684)) (.node (.leaf 8969238344963) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29462018637290))
  (.node (.leaf 1321174506200039) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 410950544261529)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  107252427667607) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 44733827616675)) (.node (.leaf 79697038931571) (.empty))) (.node (.node (.leaf
  80593653307286) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  36243825933197) (.empty))) (.empty)) (.node (.node (.node (.leaf 84549882342339) (.empty))
  (.empty)) (.node (.node (.leaf 282484708446496) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 32550646402504)) (.empty)) (.node (.node (.leaf
  20660611977526) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  72536691530498)) (.empty)) (.node (.node (.leaf 37862798309058) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 69307702277063) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 32565657204120)) (.node (.leaf 28809371381559) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 6551549505580) (.empty))) (.empty)) (.node
  (.node (.node (.leaf 7911415336667) (.empty)) (.empty)) (.node (.node (.leaf 47786818222210)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  31986865729131)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  54039774097323)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 108951298305591)) (.node (.leaf 31659626048143) (.empty))) (.node (.node (.leaf
  456306908838706) (.empty)) (.empty))) (.node (.node (.node (.leaf 19331673893483) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 128976866129396) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 25287741567527) (.empty)) (.empty)) (.node (.node (.leaf
  21516484361117) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 69964651074816)) (.empty)) (.node (.node (.leaf 115218840671244)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 184226244650020))
  (.empty)) (.node (.node (.leaf 29610672150859) (.empty)) (.empty))) (.node (.node (.node (.leaf
  9301392081353) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 81917900658058)) (.node (.leaf 32567821977778) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 144548728431810)) (.node (.leaf 11396123121839) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.leaf 45428636545616) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 190464396437826)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 87194455580363)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 70493145049253)) (.node (.leaf
  47780667451025) (.empty))) (.node (.node (.leaf 63284885046433) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 61529855630377) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 15902542993125) (.empty))) (.empty)) (.node (.node (.node (.leaf
  41437605253376) (.empty)) (.empty)) (.node (.node (.leaf 23622570474893) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 87164281185976))
  (.empty)) (.node (.node (.leaf 81058507470848) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 1005365145731466)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  147561540734743) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 99041404411402)) (.node (.leaf 10876702725707) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 11956915283088) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 97043335230464) (.empty)) (.empty)) (.node (.node (.leaf 39204328572040) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 25212120153521))
  (.empty)) (.node (.node (.leaf 60929303917210) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 31912078067228)) (.node (.leaf 683244684286049) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 40155128844933)) (.node
  (.leaf 31600738222701) (.empty))) (.node (.node (.leaf 125782911178280) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 57517254147363) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.leaf 10587105860153) (.empty)) (.empty)) (.node (.node (.leaf
  36396484212428) (.empty)) (.empty))))))))))

/-- Certificate definition `quadSub2_2`. -/
def quadSub2_2 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  28627891715192) (.empty))) (.node (.node (.leaf 16721006906547) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 116690615182546)) (.node (.leaf 77882577677254)
  (.empty))) (.node (.node (.leaf 94836248524266) (.empty)) (.empty))) (.node (.node (.node (.leaf
  346362003291511) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 104450238415180)) (.empty)) (.node (.node (.leaf 91690118157661) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 76060664206076)) (.node (.leaf
  68335540660090) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 21860508759568)) (.empty)) (.node (.node (.leaf 370878333137196) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 107882157189884)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 9462480771153) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 35810482172427)) (.node (.leaf 121983120516628)
  (.empty))) (.node (.node (.leaf 249915665880509) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 71175643565971) (.empty))) (.empty)) (.node (.node (.node (.leaf
  12752185690113) (.empty)) (.empty)) (.node (.node (.leaf 87949822898919) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 71599728282542))
  (.empty)) (.node (.node (.leaf 126976310577058) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 278910940512959)) (.node (.leaf 8849521357545) (.empty))) (.node
  (.node (.leaf 15249638241666) (.empty)) (.empty))) (.node (.node (.node (.leaf 16565294159552)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  82575520329330)) (.node (.leaf 61376386684021) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 14320021709649) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.leaf 61262182122676) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 223860554691436)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 45797385687812)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 35825980576628)) (.node (.leaf 19404528733071) (.empty))) (.node (.node
  (.leaf 34772438941251) (.empty)) (.empty))) (.node (.node (.node (.leaf 34658519907435)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 34549595061022)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 15042199494549) (.empty)) (.empty)) (.node
  (.node (.leaf 32013459385345) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 24816723014260)) (.node (.leaf 1274475469109777) (.empty)))
  (.node (.node (.leaf 14946419514742) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 377104048305980)) (.node (.leaf 16737050160274) (.empty))) (.node (.node (.leaf
  57297711175161) (.empty)) (.empty))) (.node (.node (.node (.leaf 50667762879180) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 44202254219072)) (.node
  (.leaf 115952806265472) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 409826131656377)) (.node (.leaf 10853410982750) (.empty))) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 25496367616765)) (.node (.leaf
  33448271381577) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  383969467159663)) (.empty)) (.empty)) (.node (.node (.node (.leaf 129862257701220) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 30277693691156)) (.node
  (.leaf 8597573353776) (.empty))) (.node (.node (.leaf 162358913241962) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 41780428285065) (.empty))) (.empty))
  (.node (.node (.node (.leaf 32021217484571) (.empty)) (.empty)) (.node (.node (.leaf
  55574087775848) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 36826020934652)) (.empty)) (.node (.node (.leaf 403482009251332) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 638777225003226)) (.empty))
  (.node (.node (.leaf 36436070104530) (.empty)) (.empty))) (.node (.node (.node (.leaf
  17073459006330) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 51421923628302)) (.node (.leaf 66387643870009) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 5947902052730) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 20437708025500) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 37470228979544)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 85675593361784)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 52991663697640)) (.node (.leaf 13707314682940) (.empty))) (.node (.node
  (.leaf 33342010289058) (.empty)) (.empty))) (.node (.node (.node (.leaf 13630413109776)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 54060511864616)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 59566239076880) (.empty)) (.empty)) (.node
  (.node (.leaf 17423135876622) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 18015370005957)) (.node (.leaf 34871436329490)
  (.empty))) (.node (.node (.leaf 111955723429497) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 119500263486396)) (.node (.leaf 54822413099223) (.empty))) (.node
  (.node (.leaf 285055366614568) (.empty)) (.empty))) (.node (.node (.node (.leaf 9867799173292)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  30320104514005)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  95044078939086)) (.node (.leaf 29296269011942) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 36332470161870)) (.node (.leaf 48581179982754)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 51020772831725))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 84877776997807) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 51423346899378)) (.node (.leaf
  48239066994811) (.empty))) (.node (.node (.leaf 59396452452638) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 9547591549823) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 28436821191885) (.empty)) (.empty)) (.node (.node (.leaf 51497073257589) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 43389424444152))
  (.empty)) (.node (.node (.leaf 88188455211128) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 136714474096689)) (.node (.leaf 9330504981900) (.empty))) (.node
  (.node (.leaf 38351074380568) (.empty)) (.empty))) (.node (.node (.node (.leaf 30631746060286)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  45959271293745)) (.node (.leaf 63746905728520) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 9526984866518) (.empty))) (.empty)) (.node (.node (.node (.leaf
  7612677909155) (.empty)) (.empty)) (.node (.node (.leaf 14793429378214) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 19848773226347)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 129338833567177)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 75489052279840)) (.node (.leaf
  141423417818435) (.empty))) (.node (.node (.leaf 135243125530490) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 18596239493355) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 34453841841717) (.empty))) (.empty)) (.node (.node (.node (.leaf
  33727644858927) (.empty)) (.empty)) (.node (.node (.leaf 224498961471765) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  27371925625246)) (.empty)) (.node (.node (.leaf 21437937598557) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 669433654104103)) (.empty)) (.node (.node (.leaf
  50785835234152) (.empty)) (.empty))) (.node (.node (.node (.leaf 13534473845406) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 81136453370706)) (.node
  (.leaf 69938929726819) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 88814388955556)) (.node (.leaf 111831751357906) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.leaf 98916810533996) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 243976895948046)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.leaf 382426720256355)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 1139444203799289)) (.node (.leaf 13056622194843) (.empty))) (.node
  (.node (.leaf 42338932724416) (.empty)) (.empty))) (.node (.node (.node (.leaf 2336860366642730)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 38769689199829)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 169590083952698) (.empty)) (.empty)) (.node
  (.node (.leaf 264961397199629) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 44029991132252)) (.empty)) (.node (.node (.leaf 140930078680214)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 86326752942593))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 13862613991797) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 27925087425826)) (.node (.leaf
  16324903823077) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  32887094959543) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 18445790928530)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  19156335239443)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  106214395443655)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 52392684151872)) (.node (.leaf 35444282533240) (.empty))) (.node (.node (.leaf
  133850156812900) (.empty)) (.empty))) (.node (.node (.node (.leaf 18490861798228) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.leaf 35152024076331) (.empty))
  (.empty)) (.node (.node (.leaf 19067766240690) (.empty)) (.empty)))))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 16487444971028)) (.node (.leaf
  49564132343360) (.empty))) (.node (.node (.leaf 18608895375145) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 55103401855572)) (.node (.leaf 85309579630757)
  (.empty))) (.node (.node (.leaf 25978429356987) (.empty)) (.empty))) (.node (.node (.node (.leaf
  14071974560635) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 15077441668150)) (.empty)) (.node (.node (.leaf 38465471350824) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 102863000010619)) (.node (.leaf
  20268751317097) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 20387126225016)) (.empty)) (.node (.node (.leaf 4942155010119560) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 642724546368258)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 143745000840799) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 259047072630400)) (.node (.leaf 30323881005317)
  (.empty))) (.node (.node (.leaf 119097845542019) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 7405624478105) (.empty))) (.empty)) (.node (.node (.node (.leaf
  106434693385314) (.empty)) (.empty)) (.node (.node (.leaf 90217525037008) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 89941059876765))
  (.empty)) (.node (.node (.leaf 27939917710060) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 237211046907028)) (.node (.leaf 5990447062478) (.empty))) (.node
  (.node (.leaf 28012873991793) (.empty)) (.empty))) (.node (.node (.node (.leaf 27576375475024)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  47997556518512)) (.node (.leaf 33126444246156) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 58372705310812) (.empty))) (.empty)) (.node (.node (.node (.leaf
  16633634746571) (.empty)) (.empty)) (.node (.node (.leaf 102112728977605) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 71494711718647))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 96756829237759))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  30750326511826)) (.node (.leaf 67646698335680) (.empty))) (.node (.node (.leaf 58172268348930)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 86959412041758) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 50197288159359) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 17310166931191) (.empty)) (.empty)) (.node (.node (.leaf 39208769941481) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  94508376688139)) (.empty)) (.node (.node (.leaf 14912968303478) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 795231007587952)) (.node (.leaf 11725153812821)
  (.empty))) (.node (.node (.leaf 22646765327103) (.empty)) (.empty))) (.node (.node (.node (.leaf
  75520360794948) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 42860755499262)) (.node (.leaf 120489263564792) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 121623685069618)) (.node (.leaf 7156780404431) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 18672834234250))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 145830210674743))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  29378680054992)) (.node (.leaf 70400214940076) (.empty))) (.node (.node (.leaf 91357046341290)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 20920637597727)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 96915622653773) (.empty)) (.empty)) (.node
  (.node (.leaf 503732020899598) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 62039093470646)) (.empty)) (.node (.node (.leaf 31523281581949)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 250457976510785))
  (.empty)) (.node (.node (.leaf 70071729540724) (.empty)) (.empty))) (.node (.node (.node (.leaf
  27353525122295) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 43273944977699)) (.node (.leaf 43906342701260) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 14734920616558) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 24807085950785) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 46438128474412)) (.empty)) (.node (.node (.leaf 73082055884520) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 59718404820876)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 30336250507475)) (.node
  (.leaf 18544199621986) (.empty))) (.node (.node (.leaf 543782115525441) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 58786893287082) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 141029246458056) (.empty))) (.empty)) (.node (.node (.node (.leaf
  38444694237805) (.empty)) (.empty)) (.node (.node (.leaf 34869339481281) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  24790934082826)) (.node (.leaf 119629641490797) (.empty))) (.node (.node (.leaf 77075621453084)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 149610813858639))
  (.node (.leaf 23284305083160) (.empty))) (.node (.node (.leaf 41351774741615) (.empty))
  (.empty))) (.node (.node (.node (.leaf 10311465513392) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 46276081418228)) (.node (.leaf 316671759424248)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 206813962965601))
  (.node (.leaf 15218284171592) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 55890488445138)) (.node (.leaf 57998189830699) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 148794863482570)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 28435360253636) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 21208534384166)) (.node (.leaf 21491847446344)
  (.empty))) (.node (.node (.leaf 98376554387966) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 24354517764560) (.empty))) (.empty)) (.node (.node (.node (.leaf
  141940066078411) (.empty)) (.empty)) (.node (.node (.leaf 33711020098917) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 30204285436893))
  (.empty)) (.node (.node (.leaf 21560778315108) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 69040978240130)) (.empty)) (.node (.node (.leaf 41043227305550)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 47090742551278) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 20185079124248)) (.node (.leaf
  34271617447228) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  50868572563845) (.empty))) (.empty)) (.node (.node (.node (.leaf 9007550422560) (.empty))
  (.empty)) (.node (.node (.leaf 21247104617526) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 260018120268188)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 65133957757504)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 589182769054147)) (.node (.leaf 9221111283904)
  (.empty))) (.node (.node (.leaf 54495795297293) (.empty)) (.empty))) (.node (.node (.node (.leaf
  240536519270240) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  64392262707567) (.empty))) (.empty)) (.node (.node (.node (.leaf 21379048594747) (.empty))
  (.empty)) (.node (.node (.leaf 53482900770668) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 22468137177996)) (.empty)) (.node (.node
  (.leaf 477931375671288) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 263846906972378)) (.empty)) (.node (.node (.leaf 112220423827033) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 12245805650428) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 140136457614034)) (.node (.leaf 99213935404041) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 722705955172646)) (.node (.leaf
  51683004858114) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 39191549330672)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  80049587956969)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  39938035659056)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 37627055885254)) (.node (.leaf 79499512792701) (.empty))) (.node (.node (.leaf
  36246709251273) (.empty)) (.empty))) (.node (.node (.node (.leaf 213790619199711) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 19261987254117) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 11299801880406) (.empty)) (.empty)) (.node (.node (.leaf
  29694161590216) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 22183368864458)) (.empty)) (.node (.node (.leaf 59906885237832) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 241851890532623)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 12335851115700) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 18083230480580)) (.node (.leaf 11948344031341)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 19432098169475)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 20209611245980) (.empty)) (.empty)) (.node
  (.node (.leaf 31201864866404) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 44209546651295)) (.empty)) (.node (.node (.leaf 118581763856201) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 124687630918526)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 85803694614654)) (.node
  (.leaf 24212155472022) (.empty))) (.node (.node (.leaf 297628458530186) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 87712162237480) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.leaf 22138105211235) (.empty)) (.empty)) (.node (.node (.leaf
  527627697276604) (.empty)) (.empty))))))))))

/-- Certificate definition `quadSub2_3`. -/
def quadSub2_3 : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.leaf
  68774430781543) (.empty))) (.node (.node (.leaf 24363483285992) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 115352080365447)) (.node (.leaf 124683899243222)
  (.empty))) (.node (.node (.leaf 43436624188328) (.empty)) (.empty))) (.node (.node (.node (.leaf
  30261603089031) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 23393464739163)) (.empty)) (.node (.node (.leaf 81378719010661) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 119459672755603)) (.node (.leaf
  24095723208066) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 13041072229299)) (.empty)) (.node (.node (.leaf 336621615913147) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 300452222379216)) (.empty))
  (.empty)) (.node (.node (.node (.leaf 18112406650540) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 51023140971688)) (.node (.leaf 68728280827811)
  (.empty))) (.node (.node (.leaf 162976363976223) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 8395561835969) (.empty))) (.empty)) (.node (.node (.node (.leaf
  27071832156232) (.empty)) (.empty)) (.node (.node (.leaf 33200763270435) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  642647858062790)) (.empty)) (.node (.node (.leaf 37727528277316) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 799211869562366)) (.node (.leaf 7648207387028)
  (.empty))) (.node (.node (.leaf 25817742478272) (.empty)) (.empty))) (.node (.node (.node (.leaf
  61756292734151) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 133935278950285)) (.node (.leaf 19655611294534) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 39739976151938) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 34166644755127) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 50845411255613)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 52656617152578)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 30863703690981)) (.node (.leaf 18976975958778) (.empty))) (.node (.node
  (.leaf 69229960009014) (.empty)) (.empty))) (.node (.node (.node (.leaf 78520064689995)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 193705774234475)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 10460840968351) (.empty)) (.empty)) (.node
  (.node (.leaf 39276668231734) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 40337841509362)) (.empty)) (.node (.node (.leaf
  13355719007019) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  199822560108805)) (.node (.leaf 17367427775205) (.empty))) (.node (.node (.leaf 38755593465614)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 23893214959001) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 78521856278499)) (.node (.leaf
  55604553103058) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  164011131334313)) (.node (.leaf 10316054416119) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 21885376876649)) (.node (.leaf 81092447138553)
  (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 470279387702303))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  50989960382472)) (.node (.leaf 19545739226943) (.empty))) (.node (.node (.leaf 745522379581855)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 72914134708147)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 27615013741176) (.empty)) (.empty)) (.node
  (.node (.leaf 229432571094857) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 16567379478950)) (.empty)) (.node (.node (.leaf 108107234676355)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 145551788119430))
  (.empty)) (.node (.node (.leaf 46123913690507) (.empty)) (.empty))) (.node (.node (.node (.leaf
  61090243181946) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 31461779986704)) (.node (.leaf 433626243751247) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 10049134248772) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 91838889540419) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 109203586758898)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 104010461177838)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 31656127024719)) (.node (.leaf 9921649966948) (.empty))) (.node (.node
  (.leaf 39624857585903) (.empty)) (.empty))) (.node (.node (.node (.leaf 23634569683826)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 174427997222289)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 88542551636662) (.empty)) (.empty)) (.node
  (.node (.leaf 27784880652225) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 13766079793528)) (.node (.leaf 83068051008885)
  (.empty))) (.node (.node (.leaf 34162579732007) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 79212039231112)) (.node (.leaf 92013208984872) (.empty))) (.node
  (.node (.leaf 111754107278024) (.empty)) (.empty))) (.node (.node (.node (.leaf 9102219696563)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  19377308953539)) (.node (.leaf 4822274869785129) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 243301482053574)) (.node (.leaf 122313823894694) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  198551780107451)) (.node (.leaf 27824685526170) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 77704408897173)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  23972382235138) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 37657100448208)) (.node (.leaf 16447229460433) (.empty))) (.node (.node (.leaf
  66275712071821) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  11396277347889) (.empty))) (.empty)) (.node (.node (.node (.leaf 97991652834734) (.empty))
  (.empty)) (.node (.node (.leaf 20340746521245) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 20784646382997)) (.empty)) (.node (.node (.leaf
  36429460429808) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  116119930591932)) (.node (.leaf 14047579911999) (.empty))) (.node (.node (.leaf 123883473200681)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 69260220584158) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 28111040655096)) (.node (.leaf
  25478221895404) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  22781583410186) (.empty))) (.empty)) (.node (.node (.node (.leaf 7063072796250) (.empty))
  (.empty)) (.node (.node (.leaf 23188399649955) (.empty)) (.empty)))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 51490439483663)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.node (.empty) (.leaf 177784639211923)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 120688832219898)) (.node (.leaf 15289628506780)
  (.empty))) (.node (.node (.leaf 53745374260060) (.empty)) (.empty))) (.node (.node (.node (.leaf
  62514673044458) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  71422622673840) (.empty))) (.empty)) (.node (.node (.node (.leaf 75672564356610) (.empty))
  (.empty)) (.node (.node (.leaf 44708795275440) (.empty)) (.empty)))))))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 19223646969225)) (.empty)) (.node (.node
  (.leaf 48634994751788) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 403709795843306)) (.empty)) (.node (.node (.leaf 30490219996005) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 18002447875599) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 142145834920267)) (.node (.leaf 28965521000684) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 90180070781818)) (.node (.leaf
  23035673853712) (.empty))) (.empty)) (.node (.empty) (.node (.node (.leaf 59018457620346)
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  170440033300813)) (.node (.leaf 50819739010650) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 49096972314698)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.leaf 166400370547462)) (.node (.leaf 33730621252953) (.empty)))
  (.node (.node (.leaf 45635852624472) (.empty)) (.empty))) (.node (.node (.node (.leaf
  176024773589412) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf
  48674997307079) (.empty))) (.empty)) (.node (.node (.node (.leaf 21194999460030) (.empty))
  (.empty)) (.node (.node (.leaf 388809302956828) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 12720398265656)) (.empty)) (.node (.node (.leaf
  129147084584176) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  172305066904974)) (.empty)) (.empty)) (.node (.node (.node (.leaf 8546244073592) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 27319317502050)) (.node
  (.leaf 13368113529713) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 61034386670617) (.empty))) (.empty)) (.node (.node (.node (.leaf 13670454705675)
  (.empty)) (.empty)) (.node (.node (.leaf 18216773397709) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 20252913520411)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 577449031636839)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.leaf 166982936171575)) (.node (.leaf
  85658818149762) (.empty))) (.node (.node (.leaf 695887966123700) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 25470671633141) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.node (.leaf 80134754146672) (.empty)) (.empty)) (.node (.node (.leaf 66765216837859)
  (.empty)) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 30837649845897)) (.node (.leaf 44234124190434) (.empty))) (.node (.node
  (.leaf 54821467143828) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 83189578707786)) (.node (.leaf 24623876827314) (.empty))) (.node (.node (.leaf
  65546669455716) (.empty)) (.empty))) (.node (.node (.node (.leaf 11819425530294) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 26572051673565))
  (.empty)) (.node (.node (.leaf 66071793185970) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 53073183309002)) (.node (.leaf 72506320134674) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 43720915327548))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 127986129109152))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 34556680790670) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 59264947658702)) (.node (.leaf
  99273058095600) (.empty))) (.node (.node (.leaf 48512316757540) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 7987313816636) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 63200038315909) (.empty)) (.empty)) (.node (.node (.leaf 227868515735124)
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  76269538996780)) (.empty)) (.node (.node (.leaf 69427588827366) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.node (.empty) (.leaf 95302920428846)) (.node (.leaf 6449541216956)
  (.empty))) (.node (.node (.leaf 17830303297223) (.empty)) (.empty))) (.node (.node (.node (.leaf
  11531590964803) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 26957343929873)) (.node (.leaf 81098401322620) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 25382253719706) (.empty))) (.empty)) (.node (.node (.node
  (.leaf 11024628030713) (.empty)) (.empty)) (.node (.node (.leaf 32184725847873) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 31203475094958))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 877885432154430))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  70891887517318)) (.node (.leaf 29979215840781) (.empty))) (.node (.node (.leaf 286177919265874)
  (.empty)) (.empty))) (.node (.node (.node (.leaf 42954275506387) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 14972152294755) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 158832285297025) (.empty)) (.empty)) (.node (.node (.leaf 95566452415383)
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 25637921891064)) (.empty)) (.node (.node (.leaf 18177881904254) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.empty) (.leaf 1254563653637034)) (.empty)) (.node (.node
  (.leaf 22780994239720) (.empty)) (.empty))) (.node (.node (.node (.leaf 40295113301117)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  59993587063390)) (.node (.leaf 131153344061836) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 94996138777896)) (.node (.leaf 11580511269569) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 23019128606184))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 250729733193784))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf
  118438289325255)) (.node (.leaf 30852368439413) (.empty))) (.node (.node (.leaf 25971435358335)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 15178470063108)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 40235589138443) (.empty)) (.empty)) (.node
  (.node (.leaf 100340477587617) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 298749077660563)) (.empty)) (.node (.node (.leaf 75813307906641)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 95769363338262))
  (.empty)) (.node (.node (.leaf 116736111356430) (.empty)) (.empty))) (.node (.node (.node (.leaf
  131753330059582) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 92347276805546)) (.node (.leaf 19269990892567) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 11057264552206) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 41170312184696) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 32136132151572)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 32171137561463)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 46880738961238)) (.node (.leaf 150556594338532) (.empty))) (.node (.node
  (.leaf 370068035167254) (.empty)) (.empty))) (.node (.node (.node (.leaf 46769227567650)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 1868485065341530)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 14841563194388) (.empty)) (.empty)) (.node
  (.node (.leaf 31452396342337) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 42692479175174)) (.node (.leaf 174410686219482)
  (.empty))) (.node (.node (.leaf 136368339344170) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 523892794650398)) (.node (.leaf 10951593216242) (.empty))) (.node
  (.node (.leaf 108042316171151) (.empty)) (.empty))) (.node (.node (.node (.leaf 88232582079027)
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf
  121984941312829)) (.node (.leaf 348795862724109) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 1673128498399613)) (.node (.leaf 7943915167914) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 26580173158110))
  (.node (.leaf 64406051978393) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 101609407274155)) (.empty)) (.empty)) (.node (.node (.node (.leaf
  79724448437893) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 24712140016838)) (.node (.leaf 14823558035891) (.empty))) (.node (.node (.leaf
  40300207813863) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  289585531367693) (.empty))) (.empty)) (.node (.node (.node (.leaf 88464227962912) (.empty))
  (.empty)) (.node (.node (.leaf 73646998516880) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 34498355621433)) (.empty)) (.node (.node (.leaf
  67457929317251) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf
  99920030464226)) (.empty)) (.node (.node (.leaf 73489838891885) (.empty)) (.empty))) (.node
  (.node (.node (.leaf 17109921108959) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 38273444875100)) (.node (.leaf 116122801575917) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 13614787817303) (.empty))) (.empty))
  (.node (.node (.node (.leaf 10406731613273) (.empty)) (.empty)) (.node (.node (.leaf
  12501206676287) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 107878001575175)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty)
  (.leaf 41811250796275)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.leaf 69210066011105)) (.node (.leaf 13224605609377) (.empty))) (.node (.node (.leaf
  43931846608149) (.empty)) (.empty))) (.node (.node (.node (.leaf 42589725212993) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 27993828076640) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 21809457202212) (.empty)) (.empty)) (.node (.node (.leaf
  26398061537754) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 43200503572868)) (.empty)) (.node (.node (.leaf 73093806723411) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 576709525106776)) (.empty))
  (.node (.node (.leaf 25137804364580) (.empty)) (.empty))) (.node (.node (.node (.leaf
  7236306223905) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.leaf 46969670902948)) (.node (.leaf 367515751703635) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 14313813271803) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.leaf 30621355439750) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 347611562366492)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.leaf 40851065669235)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.empty) (.leaf 81718926850014)) (.node (.leaf 53407132849280) (.empty))) (.node (.node
  (.leaf 23056589175676) (.empty)) (.empty))) (.node (.node (.node (.leaf 67477755934840)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 11070905098110)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 15618877669480) (.empty)) (.empty)) (.node
  (.node (.leaf 24864604007431) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 27006128038408)) (.empty)) (.node (.node (.leaf 124400782080290)
  (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.empty) (.leaf 342026274224903))
  (.empty)) (.empty)) (.node (.node (.node (.leaf 12964594438738) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.leaf 19835257165045)) (.node (.leaf
  13345763988934) (.empty))) (.node (.node (.leaf 1816896407126271) (.empty)) (.empty))) (.empty))
  (.node (.node (.node (.empty) (.node (.leaf 40883808298803) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 19539143125107) (.empty)) (.empty)) (.node (.node (.leaf 45978510006696) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 27703126964456))
  (.empty)) (.node (.node (.leaf 47473549661026) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.empty) (.leaf 36449302304523)) (.node (.leaf 111506650523361) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.leaf 72609923034369)) (.node
  (.leaf 27985676665286) (.empty))) (.node (.node (.leaf 72314351309306) (.empty)) (.empty)))
  (.node (.node (.node (.leaf 50573880163480) (.empty)) (.empty)) (.empty))) (.node (.empty)
  (.node (.node (.node (.leaf 9719414118112) (.empty)) (.empty)) (.node (.node (.leaf
  113858032834021) (.empty)) (.empty))))))))))

end Papers.arxiv_2110_07264
