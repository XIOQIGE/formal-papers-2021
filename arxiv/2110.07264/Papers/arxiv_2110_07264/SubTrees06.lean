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
# Precomputed sparse incoming-weight trees (block 6) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree30Val`. -/
def subTree30Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 14861355397346) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 12499703831087)
  (.empty))) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 29485186220752)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 12744666322865) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  14692585046111) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 66043044702816)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 17675749313433) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 20897317308277) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 21844509097831)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 14380392469667) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 13360276828121) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 25330219223865) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 21968027214101)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 23574890059749)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 12401415535023) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  21378537739649) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 15731050119977) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 109613765679111)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 14927160150620)
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 6720202774030) (.empty))) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 15572228278808)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 83726650215978) (.empty))) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 31251457397429)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 15531059912587) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 26027075238800) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 8819409282788) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 43965796122480) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 38723940050634)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 21011212169956) (.empty)) (.empty)) (.empty))))) (.empty))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 20814502291134))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 22626119862360)
  (.empty))) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 17968592588446) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 37265678912973) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 10426965953744) (.empty))
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 36600106515120)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 17987514520270) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 37689155402234))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 12819357364554)
  (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 7911415336667) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  69964651074816)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 97043335230464) (.empty))
  (.empty)) (.empty))))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 12752185690113) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 8849521357545) (.empty))) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 24816723014260)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 16737050160274) (.empty))) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 18015370005957)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 54822413099223) (.empty))) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 28436821191885) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 9330504981900) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 7612677909155) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 27371925625246)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 16487444971028)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  106434693385314) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 5990447062478) (.empty))) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 16633634746571) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  94508376688139)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  11725153812821) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 24790934082826)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 23284305083160) (.empty)))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 9007550422560) (.empty)) (.empty)) (.empty))))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 22468137177996)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 20209611245980) (.empty)) (.empty)) (.empty)))))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 27071832156232) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7648207387028) (.empty)))
  (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 40337841509362)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.leaf 17367427775205) (.empty))) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  13766079793528)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  92013208984872) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 14047579911999) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 7063072796250) (.empty))
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 19223646969225)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  13670454705675) (.empty)) (.empty)) (.empty))))) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 30837649845897)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 24623876827314) (.empty))) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  63200038315909) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 6449541216956) (.empty))) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 11024628030713) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  25637921891064)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 42692479175174))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 10951593216242)
  (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 10406731613273) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  43200503572868)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 19539143125107) (.empty))
  (.empty)) (.empty))))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 25646857674561)
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 16369413231144) (.empty))) (.empty)) (.empty))) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 44608792601966)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 22652275258812) (.empty))) (.empty))
  (.empty))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 63298732596380) (.empty)) (.empty)) (.empty))))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 20887574737074)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 25413058082650) (.empty))) (.empty)) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 11449755017048) (.empty)) (.empty)) (.empty)))))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  50310530809407)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 38477575121091))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 24038130039740) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7792867741795) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 28760135364331)
  (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 28700599422120)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 36305671294062)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 14541463530894) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 108181787183749) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 27098216324691) (.empty))
  (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 39641671432036)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  25073784481759) (.empty)) (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  46585211768001) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 13100247951820) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  13439532305968)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  26490192358667) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 11393907942665)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 32648302364205) (.empty)))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 20556244167520) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 12006768557391) (.empty)) (.empty)) (.empty))))) (.empty)))
  (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 22387341977284))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 10817120707229) (.empty)) (.empty))
  (.empty))))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 47109452511048)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 69694041252956) (.empty))) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 32861563632494) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  11798569334288) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 19848488396284) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 57709413507868)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 190336616428516)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 20126795042026) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  16574609489084) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 122650036864839)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 73228491511267) (.empty)) (.empty)) (.empty))))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 23473767605131) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 14086183118528) (.empty))) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  11822486879651)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  62564624362495) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 17144312557845)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 28493332494265) (.empty)))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 80245735683915) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 16793670498758) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13933794674468) (.empty)) (.empty))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  96675645317197)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 31936710207536))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 37689571444151) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 10187312619333) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 24322209760152)
  (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 162927725369640)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.leaf 9278093991657) (.empty))) (.empty)) (.empty))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  15542411057695)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf
  40005924915614) (.empty))) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15423665073488) (.empty)) (.empty))
  (.empty))))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  35206469680763)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 30712262859053) (.empty))
  (.empty)) (.empty))))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 16885201721985) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  22990776584417) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 128440921788384) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 22972346129120)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.leaf 21616219240398) (.empty))) (.empty))
  (.empty))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 10577151663719)) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.leaf 20731718918995) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  24301891047004) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 9179658597033) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 29369746507716)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 148655036179830)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 9689601019449) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 29999694965534) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 41005386192016)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 16415854575518)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 22019835059333) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  19253477581200) (.empty)) (.empty)) (.empty))))) (.empty))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 39757531627380)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.leaf 53910365704040) (.empty))) (.empty)) (.empty))) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  26454657850868) (.empty)) (.empty)) (.empty))))) (.empty))))))))

/-- Certificate definition `subTree31Val`. -/
def subTree31Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 16726873253736) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 40160666900493)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 20653790554070) (.empty)) (.empty)) (.empty)))) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 97455805661676))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 22929534632986) (.empty))) (.empty)) (.node
  (.node (.node (.leaf 82087324586390) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 66189124064305) (.empty))) (.empty))
  (.node (.node (.node (.leaf 26543918045804) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 37532653405797)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 23056785969678) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 19654804929749)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  18801309973828) (.empty))) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15399123799833) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 6747785202706) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 96297123475988)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  46630411507793) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 13828943208758)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 56655715228411) (.empty))) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 8297036231179) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 12439156710280) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 58960268329800))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 68952172192153) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 37650091874110) (.empty))) (.empty)) (.empty)))) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  45024277184443) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 124529348494267)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 14731824124774) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 30220273439144)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 19508723263116) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 31138451103478) (.empty)))
  (.empty)) (.node (.node (.node (.leaf 33751976528370) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29132363786641)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 41602943927985) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 11605774949617)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  55151207773770) (.empty))) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 29369273380911) (.empty))) (.empty))
  (.node (.node (.node (.leaf 38669381864949) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 15828969824642) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  57234870605201)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 67723589898656) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 21522595125894)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 34069285156928) (.empty))) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 36243825933197) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 32550646402504)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 11956915283088) (.empty))) (.empty)) (.empty))))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 71175643565971) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 71599728282542))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 50667762879180) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  36826020934652)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 9867799173292)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 9547591549823) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 43389424444152)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 13534473845406) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 44029991132252)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 32887094959543)
  (.empty))) (.empty)) (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 85309579630757) (.empty))) (.empty)) (.node (.node
  (.node (.leaf 14071974560635) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 3513709547307) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 89941059876765))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 75520360794948) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  62039093470646)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 14734920616558) (.empty))) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 10311465513392)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 24354517764560) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 30204285436893)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 19432098169475) (.empty))) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 30261603089031) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 8395561835969) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 642647858062790))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 23893214959001) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  16567379478950)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 4319292691207)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 11396277347889) (.empty))) (.empty)) (.node (.node (.node (.leaf
  97991652834734) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 20784646382997)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  18002447875599) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 6037902840438)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 61034386670617) (.empty))) (.empty))
  (.empty)))) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 11819425530294) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7987313816636) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  76269538996780)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 40295113301117) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 298749077660563)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 11057264552206) (.empty))) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 88232582079027) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 34498355621433)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 40883808298803) (.empty))) (.empty)) (.empty))))
  (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 24784704664131) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 93257383911196))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 26564155716404) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  115435915401682)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 53345006294544)
  (.empty))) (.empty)) (.node (.node (.node (.leaf 18012571785484) (.empty)) (.empty)) (.empty))))
  (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  21122804302357) (.empty))) (.empty)) (.node (.node (.node (.leaf 47499347128407) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  21304841198626)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 11422734675955) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 31545327220525)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 43939960607738) (.empty))) (.empty)) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 531008066273800) (.empty))) (.empty)) (.node (.node (.node (.leaf 22615505626016)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 66163396409278)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  23405502007453) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 27340309537495)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 20004017607981) (.empty))) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 18024888780105) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 35684493438986) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 18884109036838))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 51249165956270) (.empty)))
  (.empty)) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 36412382032662) (.empty)) (.empty)) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  924714842971470)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 12371834861865) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 54204777767556)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 25634789348059) (.empty))) (.empty)) (.node (.node (.node (.leaf 82395752915441)
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 17471926598087)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 21328242275821)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 14431315457909)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 364411375323640) (.empty))) (.empty)) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 21540906077010) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 10090945546873) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 31753237813739))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 22391269630752) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  62887945903815)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 10907941723113) (.empty))) (.empty)) (.empty)))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 172729940297041) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 19114127594846)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 12206543287296) (.empty))) (.empty)) (.empty)))) (.empty))))))) (.node (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  214419714850203) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 149548526955169)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 15080404394726) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 25278714768295)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 12455971682865) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 17342300931613) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  124371385794430)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 13344896543376) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 25244286002365)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 18219255274095) (.empty))) (.empty)) (.empty))))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 71313510519114) (.empty))) (.empty)) (.node (.node (.node (.leaf 31550000520086)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 33185620486438)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  449544774113355) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 42317845161509)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 17486655183119) (.empty))) (.empty))
  (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 29474695965734) (.empty))) (.empty)) (.empty))))) (.node
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 16146904924243)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 10036741368932) (.empty))) (.empty)) (.empty))))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 44316567714704) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 14656655912297) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 107342922203466))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 63476691276402) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  17468367491197)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  18346039094184) (.empty))) (.empty)) (.node (.node (.node (.leaf 608077351926314) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  33725456928340)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 24377098440452) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 18982181773920) (.empty))) (.empty)) (.empty)))) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  40992461933796) (.empty))) (.empty)) (.node (.node (.node (.leaf 26227802802429) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 14566724351484) (.empty))) (.empty)) (.node (.node (.node (.leaf 61956260598784)
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 71669941345503)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 53762757213674)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 50776564506109)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 9325426369033) (.empty))) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 30738654002147) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 25431059799859)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 51588111110718)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 21419515551628)
  (.empty))) (.empty)) (.empty)))) (.empty))))))))

/-- Certificate definition `subTree32Val`. -/
def subTree32Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 23279638892134)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  7901355850358) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 10522605370606) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 79976945474442))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 6498524187054) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 12962006444886) (.empty)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 29294469153403)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 20828896983460) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  17244321109898) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 33831222954284) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 27134754769157) (.empty))) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  17152962787032)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 9103807632640) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 17256877467578) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 44783128087775)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 78970128730074)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  7504722096434) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 21409216914106) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 18845232334833)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 38841949347732)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  10825757095042) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 7958379632405) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 15625405135992) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 199275334237228)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7635640738989)
  (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 19535580360846) (.empty)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 43044940522000)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 9077368461126) (.empty))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 15982885988473) (.empty)) (.empty))
  (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 16856019498788)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  10996180224993) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 12898504901264) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 17738255717349))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 13278108552148) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29462018637290))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 6551549505580) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 19331673893483) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 9301392081353) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 15902542993125) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 87164281185976))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  21860508759568)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 16565294159552) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 34549595061022) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 25496367616765)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 5947902052730) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 13630413109776) (.empty)) (.empty)) (.empty))) (.empty)))))) (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  36332470161870)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 30631746060286) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 9526984866518)
  (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 18596239493355) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.leaf 34453841841717) (.empty))) (.empty)) (.empty)))))) (.empty))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 20387126225016)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  3891914930798) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 27576375475024) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 50197288159359) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 18672834234250)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  55890488445138)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 50868572563845) (.empty))) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 240536519270240)
  (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 12245805650428) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 22183368864458)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 13041072229299)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 61756292734151) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 193705774234475) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 21885376876649)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 10049134248772)
  (.empty))) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 4782927005356) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 198551780107451)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 22781583410186) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 62514673044458) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.empty) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  6682495425218)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  43720915327548)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 11531590964803) (.empty)) (.empty))
  (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 25382253719706)
  (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 42954275506387) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.leaf 14972152294755) (.empty))) (.empty)) (.empty)))))) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 26580173158110)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 13614787817303) (.empty))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 42589725212993) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 7236306223905) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 11070905098110) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 27006128038408))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  11192542263852)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 22101267142190) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 46460011589033)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  9909236519755) (.empty))) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 15422036645647)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 27440090894913) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 25694431278615) (.empty))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 58162722010806) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.leaf 25047878078646) (.empty))) (.empty))
  (.empty)))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 63544610449580)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 11003538690056) (.empty))) (.empty)) (.empty)))))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15509268088644)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 32535270636312) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 49492207766035)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 62616741316989)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  15797353142271) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 57175210794899) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 45445352514282) (.empty))
  (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 18573508923517)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 22251453032143)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 12963113653669) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 14496742823475) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 36705212312131) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 42510587495614)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 11974485615445) (.empty))) (.empty)) (.empty)))) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 25569139209843) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 38443948975323))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 21403169664710) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 32749250857400) (.empty)) (.empty))
  (.empty))) (.empty))))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 30928638061247)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  17892683412605) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 117571988994381) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 145569478285998) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.leaf 17158159162897) (.empty))) (.empty)) (.empty))))))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 47306008369180) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 40386974615518)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  8493602180136) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 29345316905962) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 15855294654410) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 29327035392388) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 20414705130101)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 12811333780530)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 38680932972130) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  10330214027761) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 23766287673551) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 58916249424685))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 13022756852377) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 36074230736733) (.empty)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 25055429796851)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 141542776010068) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  14776374086066) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 21241795916550) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 116840601609553) (.empty))) (.empty)) (.empty)))))) (.empty))) (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  11068531089632)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 20818346458888) (.empty))) (.empty)) (.empty))))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 25953068011494) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 26506972991278) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 26767312304098)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 15884034548361) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 86111943079682)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 11926558193103) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 45414406109289) (.empty)) (.empty)) (.empty)))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  14576811773509) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 66121344907455)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 10144785881696)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  19151426422746) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 45937825002834) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29043296968430))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 37268170353858) (.empty))) (.empty)) (.empty))))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 13497640677505) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 333404602639202)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  12803679814556) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 40522349984476) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 35693392521091)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 16196146794506)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 31066271355098) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 22696482122544) (.empty))) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 31076097648045) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.leaf 46684679395140) (.empty))) (.empty))
  (.empty)))))) (.empty)) (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 58530462583356)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 18195631562821)
  (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 12050392469712) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.leaf 14531860861357)) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))))

/-- Certificate definition `subTree33Val`. -/
def subTree33Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 394200870796512)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 46191089242175) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 32487623544267)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 37213119724317) (.empty))) (.empty)) (.empty)))))))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  25045957709253)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29228354204458)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 67031869293700)
  (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 80766775236160) (.empty)) (.empty)) (.empty))) (.empty))))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  209227871713150)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 61654909454456) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 17737562898687)
  (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 194820650125890) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 137530962358288) (.empty))) (.empty)) (.empty))))))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  26318204546926)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 50114045956513) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 46868271297066)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 169046377641758)
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 160985642243576)
  (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 21564795980162) (.empty)) (.empty)) (.empty))) (.empty)))))))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 82921821266994)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.leaf 157575183244069) (.empty)) (.empty)) (.empty))) (.empty))))) (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 49272879232883) (.empty))) (.empty)) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 20944968935880)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  191324583375368) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 62620094315492)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 297721096229907) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.leaf 31426418883249) (.empty))) (.empty))
  (.empty))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  22992501496859) (.empty)) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 309740687381932))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  232366668587740) (.empty)) (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 18861176284016) (.empty)))
  (.empty)) (.empty))))) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 38201392673042) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 241288771827120) (.empty))) (.empty)) (.empty))))))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 31986865729131)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  128976866129396) (.empty))) (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 190464396437826)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 61529855630377) (.empty)) (.empty))
  (.empty))) (.empty)))) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 223860554691436)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 34658519907435) (.empty))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 41780428285065) (.empty))) (.empty)) (.empty))))) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 37470228979544)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  54060511864616) (.empty))) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 19848773226347)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 243976895948046)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.leaf 2336860366642730) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.empty) (.node (.leaf 38769689199829) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 18490861798228) (.empty))
  (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 71494711718647)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 86959412041758) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 20920637597727) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 58786893287082) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 141029246458056) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 260018120268188)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 64392262707567) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  80049587956969)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 213790619199711) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 19261987254117) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 68151563378707) (.empty)) (.empty))
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 50845411255613)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 78520064689995) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 56639466072796) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 23634569683826) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 174427997222289) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 51490439483663)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 71422622673840) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  170440033300813)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 176024773589412) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 48674997307079) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 25470671633141) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 31203475094958)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  23019128606184)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 15178470063108) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 46769227567650) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.leaf 1868485065341530) (.empty))) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 107878001575175)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 27993828076640) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 347611562366492))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  67477755934840) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 50573880163480) (.empty)) (.empty))
  (.empty))) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 102826301596646)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 30850369332864) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 24131531416809) (.empty)))
  (.empty)) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 29798925868566) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 48668617263750)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 16845721028780) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 143602534221102) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 45232941530392)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  101338011147113)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 19722827263608) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 33457112409418) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 104243713722703)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 37908188111569) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 12726463090320) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 38408675492014) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 58931408174012) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 51500825175692)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 27351611239565) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  41650577989487)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 77092861300032) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 60574755257217) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 40963944432648) (.empty)) (.empty))
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 45004767856653)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 42975297253113) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 23124369497872) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 21392417393524) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 100798412041136) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 55571467487529)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 43692951894227) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  83509688658251)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 141605052475598) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 20905933301534) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 76888849428213) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 104778759394766)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  40643955100790)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 12062357013515) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 19589932361417) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.empty) (.node (.leaf 207895042823368) (.empty))) (.empty))
  (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 62382988265121)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 48050165788065) (.empty))) (.empty)) (.empty)))))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 98041739772922))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  37592509437020) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 24107171147136) (.empty)) (.empty))
  (.empty))) (.empty))))))))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 283676941330230)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 59329434753369) (.empty))
  (.empty)) (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 19942022099884) (.empty))) (.empty)) (.empty))))) (.node
  (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 91143568425182)) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  30247850851390) (.empty))) (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 29289747641792)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node
  (.empty) (.leaf 91745121182477)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.leaf 259592053461666) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.leaf 16149120008714) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 14668757634920) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 115564275974487)) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 53440170555073) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 63032868964282) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 25401379213184) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 113333203010708) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 78398737461866)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 35052110195439) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  237546739725503)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 125832002982058) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 17416567335757) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 27900753004332) (.empty)) (.empty))
  (.empty))) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 57349175193639)) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 33605079622055) (.empty)) (.empty))
  (.empty))) (.empty))))) (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 33746223281548) (.empty))) (.empty)) (.empty))))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 74155699891765) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.leaf 62384098649798) (.empty)))
  (.empty)) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 34150006458391)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 30891423735112) (.empty))) (.empty))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  50819832903747)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 73173838885552) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 31653944179899) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 15463950106998) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 34631811117754)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  32350058885827)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 27481962376069) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 23870498969677) (.empty)) (.empty))
  (.empty))) (.empty)))))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.node
  (.node (.node (.empty) (.leaf 68472914383583)) (.empty)) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.leaf 29739208519207) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.leaf 24896938819373) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  3084628474248894)) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 178923480549366) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.leaf 13692370311512) (.empty))) (.empty)) (.empty))))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 36008074247560) (.empty)) (.empty))
  (.empty))) (.empty))))))))))

/-- Certificate definition `subTree34Val`. -/
def subTree34Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 81558865433624) (.empty)) (.empty)) (.empty)))) (.node (.node (.node
  (.node (.node (.empty) (.leaf 31565234452787)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 34972033900429) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 16647826433061) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 29314853400826) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 67972507381743) (.empty))) (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 19895290881062) (.empty)) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 431801310897748)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  14177825314138) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 16966632144225) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 48751339353897)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 16338882257544)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 22692024570455) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 34954794067744) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 24205669687902)
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 5289830962032) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 206421534074943)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 23880846396717)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 19082804929136) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 41712249460726) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 4472308764512) (.empty))) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 28988976134308) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  15446922200233)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  27240057164916)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 10684859533172) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 58553610168770)
  (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 123135582119050) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 47875531251335) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  13577492253900) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 76908903193774)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  93407382973700)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 320407490795066) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 9188306457908) (.empty)) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 23417653771296)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 56801068944363)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  269268637415932) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 7686171458330) (.empty))) (.empty))
  (.empty)))) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  40198186884762)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 8969238344963)
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 69307702277063) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  11396123121839) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 147561540734743) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 25212120153521)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 57517254147363) (.empty))
  (.empty)) (.empty))) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 346362003291511) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.leaf 104450238415180)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.leaf 9462480771153) (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 14320021709649) (.empty))) (.empty))
  (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 10853410982750) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 17073459006330) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.empty) (.leaf 30320104514005)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 13862613991797) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 19156335239443)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 15077441668150)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 58372705310812)
  (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 7156780404431) (.empty))) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 27353525122295)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 46438128474412)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 7142047854864))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.leaf 15218284171592)
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 47090742551278) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  51683004858114) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 12335851115700) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 44209546651295)) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 19560598858773) (.empty))
  (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.empty) (.leaf 23393464739163)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 18112406650540)
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 39739976151938) (.empty))) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  10316054416119) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 16274668635351) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 61090243181946) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  109203586758898)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 19377308953539)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 69260220584158) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  23035673853712) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 8546244073592) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 20252913520411)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 26572051673565)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 11580511269569) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 32136132151572)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 7943915167914) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 289585531367693) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  17109921108959) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 14313813271803) (.empty)))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 12964594438738) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 27703126964456)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 58212551011197) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.node (.node (.node (.empty) (.leaf 24412624664547)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 20021527025184)
  (.empty)) (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 10039444857533) (.empty))) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  19289297018832) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 58284290348158) (.empty)) (.empty)) (.empty)))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 93247893085150)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  45209916452166) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 14681553152273) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 34796524993403)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 18553040867311)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 75174473571740) (.empty))
  (.empty)) (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 25490178776116) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 16019407493418)
  (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.leaf 14279930889450) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.leaf 41334557656954)) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 82369583432472)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.leaf 14809043860310) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 19590569750520) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 14895657462809) (.empty))) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 19677030209165) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  26395821932915)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  23362836057438)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 31740679165827) (.empty)) (.empty)) (.empty)))) (.empty))) (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 18863657694032)
  (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 24795127348243) (.empty))) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 24331171111969)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 78520859777461)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 37241343986516))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.node (.leaf 50327198781831) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  15129951291380) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.leaf 11189097554299) (.empty)) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.node (.node (.node (.empty) (.leaf 74508088359602)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.empty) (.leaf 41327203828492)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 21004086092357) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.empty) (.node
  (.node (.node (.node (.node (.node (.empty) (.leaf 17135464949090)) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 10527123883148) (.empty))) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 32953475105764)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 9276125572548) (.empty))) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  33265900802295) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 13117830734238)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.empty) (.leaf 80012303625938)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 12528835248556) (.empty)) (.empty)) (.empty))))
  (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  27591254741096) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 27823531854923) (.empty))) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  11051335012650) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.empty) (.leaf 26131890364020)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  63395757713922)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 25143594988321)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 12707056330206)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf
  33200818922984)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 42217695158208) (.empty))) (.empty))
  (.empty)))) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 9376510083443) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 17941352173048) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 27327595927931))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 26643822440042) (.empty))) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf
  22418484426866) (.empty)) (.empty)) (.empty)))) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 20450557099236) (.empty)))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 29708164077312) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 14837914920245)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.node (.empty) (.leaf 44989161696005)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 17610561034052) (.empty)) (.empty))
  (.empty)))) (.empty))) (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 16450305807735) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 16426484287778) (.empty)))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.leaf 17646009257366) (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.empty) (.leaf 465685739849051)) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.node (.empty)
  (.leaf 24381390343452)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.leaf 63310699860458) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.leaf 30416538538384) (.empty)) (.empty)) (.empty))))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 12036962574305) (.empty))) (.empty)) (.empty)))) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.leaf 19102149014226) (.empty)) (.empty))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf 11814824744915))
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.node (.empty) (.leaf 68202320559092)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 12293540436692) (.empty))) (.empty)) (.empty)))) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 54080207096765)
  (.empty)) (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty)
  (.leaf 18035769986195)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  16808440859076) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 48310068370067) (.empty))) (.empty)) (.empty))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 11973478866522) (.empty)) (.empty))
  (.empty)))) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 48782190798612) (.empty))) (.empty)) (.empty)))) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.leaf 23034804325346) (.empty))
  (.empty)) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.leaf
  17348409897819)) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))))))))

end Papers.arxiv_2110_07264
