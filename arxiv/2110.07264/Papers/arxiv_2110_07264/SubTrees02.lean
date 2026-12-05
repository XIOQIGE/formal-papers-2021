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
# Precomputed sparse incoming-weight trees (block 2) for Theorem 1.1
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

/-- Certificate definition `subTree10Val`. -/
def subTree10Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 215480542066841) (.empty))) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 8578063638768) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 276794976222139) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 11750155280256) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  44045219697588) (.empty)))) (.empty))))))) (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 32179402044761)
  (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 17846898921958) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 24238064450224) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 24344206866768) (.empty)))) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 29938071348462) (.empty)))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 19368527847444)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 49593686205639) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 16672848499078) (.empty)))) (.empty)))))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 30626939082321)
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 17981789674298) (.empty)))) (.empty))))))) (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 14702208384045) (.empty)))
  (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 39108592375803)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 35785222878169) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 247543360782523) (.empty)))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 22481211198918)
  (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 23786138595100) (.empty))))
  (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 47388433818249) (.empty))) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 12122296133402) (.empty)))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25607239711793) (.empty)))) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 23988466541858) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 34180106309213) (.empty))))
  (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 12553821219878) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 58781586398638) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 44434753690636)
  (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 12970469309472) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 49215128156532) (.empty))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 43978409209036) (.empty)))) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 16504162439974) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 81167247072639)
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 18026880801982) (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 36313908459418) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  17693523211060) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 20200699444318) (.empty)))) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 61012384687543)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 16635469554716) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 55054879595803) (.empty)))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 17490543134333)
  (.empty))) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  35247104430476) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 23264009168513) (.empty))) (.empty))) (.empty)) (.empty)))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  18693534139747) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 27649418351404) (.empty)))) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 23980172399682)
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 2106574658884) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 28529569841200) (.empty)))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 7564106158310)
  (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 13458568657895) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 75453782463136) (.empty)))) (.empty))))))))
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 7185662102295) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 23331537002913) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 15660438554660) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 90346974710426) (.empty))))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 19836701839789) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 37235314908592) (.empty)))) (.empty))))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  43560968933398) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 28138563770934) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 72142715413575) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 47151009370605) (.empty))))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 25639216636739) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 4411731642956)
  (.empty)))) (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 21604150013736) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 57584368104724) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  52370644097746) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 36831554762592) (.empty)))) (.empty)))))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 35117149696679) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  25452901023292) (.empty)))) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 17785779603327) (.empty))) (.empty))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 9254904577485) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 11334905397802)
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 72314501345770) (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 14578670615354) (.empty))) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 38571382814583) (.empty)))) (.empty)))))))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 31451303821235)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 2903977552096) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 49520684665613) (.empty)))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 9898266924668)
  (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 10301391404348) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 27095514782923) (.empty)))) (.empty)))))))
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  45718736430328) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 31972206042886) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 30518181602829) (.empty)))) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  13671901021335) (.empty))) (.empty))) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 46945866602233) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 7606629214386) (.empty))) (.empty))) (.empty)) (.empty))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  9053066680392) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 49025774058686) (.empty)))) (.empty))))))) (.node (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  11353548268301) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 65577385390515) (.empty)))) (.empty)))))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 6416321089248) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  13155366772288) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 20624076098280) (.empty)))) (.empty)))))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  41981841577019) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 13130093705936) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 25363641432967) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 26188442044633) (.empty))))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 12329689603579) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 28619684088224) (.empty)))) (.empty))))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12633140592476) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 18026265922541) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 54032054941193) (.empty)))) (.empty))))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  117528155309948) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 23761482054091) (.empty))))
  (.empty))))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 15661029428607) (.empty))) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 16220204972261) (.empty)))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  86202400890779) (.empty)))) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 13088143691770) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 110264994270903)
  (.empty)))) (.empty))))))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 8059497080852) (.empty))) (.empty))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.leaf 16113028661296) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20883535000484) (.empty)))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  95990876757445) (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 21070341410862) (.empty))) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 31845225091344) (.empty)))) (.empty)))))))) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 11435272320949) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 20928766770744)
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 25960625925817) (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 11694857282388) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  8032593116739) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 12315732634676) (.empty)))) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 41184154997857)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 18046717358607) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 20109066859617) (.empty)))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 26127033411322)
  (.empty))) (.empty))) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  32029218357594) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 13118236776178) (.empty))) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 14763795852260) (.empty)))) (.empty))))))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  35858038258152) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 15985139066385) (.empty)))) (.empty))))))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 8720740373770)
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 15184322279346) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 61673136689553) (.empty)))) (.empty)))))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 5896721779974)
  (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 15861810560316) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 123748433435063) (.empty))))
  (.empty)))))))) (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 12424622540066) (.empty))) (.empty))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.leaf 10568741853676) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 28889684712340) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  30440811709542) (.empty)))) (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 28649622670500) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 13395645366231) (.empty))))
  (.empty))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 20278353506291) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 22328045921297) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 36868870267917)
  (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 9569819550036) (.empty))) (.empty))) (.empty)) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 13863556586939) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node
  (.node (.node (.leaf 16638388427110) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 20697474125187) (.empty))))
  (.empty)))))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 160514037030494) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 13866607080921) (.empty)))) (.empty))))))) (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  9989514266487) (.empty))) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 54107192878735) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 18315493720569) (.empty))) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 439016496036852) (.empty))))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 9037688035070) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 75324519406969) (.empty))))
  (.empty)))))))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.node (.leaf 15631512697085) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 97149542743251) (.empty))))
  (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 9694127119670) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 8729241826937) (.empty)) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 15781480818113)
  (.empty)))) (.empty))))))) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 60338391459800) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 10432896729229) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  18947649315008) (.empty)))) (.empty)))))) (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 6610296475339) (.empty))) (.empty))) (.empty)) (.empty)))
  (.empty)))))))

/-- Certificate definition `subTree11Val`. -/
def subTree11Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 829268533473808) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.leaf 8890294307287) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  81940576485693) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50539581391424) (.empty)))))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  6565927479780) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 58848803553688) (.empty))) (.empty))) (.empty))
  (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 25861649455338) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.node (.leaf 26483451073035) (.empty)) (.node (.leaf
  19253605284629) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 37133779289906) (.empty))))) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 25969997511676) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.leaf 16222985929834) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 50442746354329) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 16944700864264) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 333109041296794)
  (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 9942374077868) (.empty))) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 39218415442264) (.empty)))
  (.node (.empty) (.node (.leaf 20529616388579) (.empty))))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 12011704858904) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  23227061469564) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 13509861100843) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 110449236593780) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 9694987040812) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 26462326797504) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 71014584972416)
  (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 9347865493391) (.empty))) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 37032537202195) (.empty)))
  (.node (.empty) (.node (.leaf 21878929802118) (.empty))))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 17514344880148) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  14097377554561) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  52073299913270) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  23584698396846) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 47072427681792) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 10257556184280)
  (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 49610357825752) (.empty))))) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 42854573668044) (.empty))))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 7170132275631) (.empty))) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  19101213111156) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 12679510186242) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  97638025520872) (.empty)))) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 41340308438480)
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 50708771107196)
  (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 48545121414450) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 35992153648715) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 14346328454813) (.empty))) (.empty))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 29662019579188) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 28053559344648) (.empty))) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 17182037734908)
  (.empty)) (.node (.leaf 7517480952540) (.empty))) (.empty))) (.empty)) (.empty)))) (.empty)))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 45276306212211) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  14797545884272) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 67317271733286) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 12149901073306)
  (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 79484167754309) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 14390168450419) (.empty)))
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 24464789638336) (.empty))) (.node (.empty) (.node (.leaf
  29692012900523) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 20007309713912) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 19798712822008)
  (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 10627428541987) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 15739962749607) (.empty))))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 21342508504011) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.leaf 26997350301350) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 31558452635344) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 27383390936336) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 57539563632023)
  (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 7831705205691) (.empty))) (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 52865386680208) (.empty)))
  (.node (.empty) (.node (.leaf 41265789956028) (.empty))))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 10966006290951) (.empty))) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  16670994342851) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 19567671349157) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 77650527664629) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 37742930458182) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 10366198037741) (.empty)) (.node (.leaf 12497249080402) (.empty))) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 32683968522046) (.empty))))) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  34997097075400) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 37483928259915) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 34915611196100)
  (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 19459049004670) (.empty)) (.empty)) (.empty))) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf 40013952763415) (.empty))))
  (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 134376284833635) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 14284752772596) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 89327649842485) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 22541875693729)
  (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 8200026625327) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 395234323842409) (.empty))) (.empty)))
  (.empty)) (.empty))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 16964354643215) (.empty))))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 163249488570845) (.empty))) (.empty))) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  57757463386999) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  87073618172802) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  31735583222590) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 291693819637615) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25166600278043)
  (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 462062157048076) (.empty))))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20835912561455) (.empty)))
  (.empty))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 16153412061021) (.empty))) (.node (.empty) (.node (.leaf
  16147911743248) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 34634818826839) (.empty))) (.empty))) (.empty)) (.empty))) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 98074493961353) (.empty))
  (.node (.leaf 53132141094460) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 21113395698531) (.empty))
  (.empty)) (.empty))) (.empty)) (.empty))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 41276272802800) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 14303869945355) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  44616117951743) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 54409526592634) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 48133318695343) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 17032711904290) (.empty))) (.empty))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 18387164578022) (.empty))) (.node (.empty) (.node (.leaf 14803433917980) (.empty)))))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  24552129732803) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 27213271533720) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node
  (.leaf 89632281971460) (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))))) (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  148201785339596) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  46844288359954) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 21860372149120) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 69996027639699) (.empty))))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 19242061813646) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 12508395252516) (.empty))) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  46401680332376) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.node (.node (.leaf 41258048677708) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.empty) (.node (.leaf
  73466102872030) (.empty)))) (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 81889858710084)
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 16900586634348)
  (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.node (.node (.leaf 64411346567377) (.empty)) (.empty)) (.empty))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 24664624138781) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 30441433996924) (.empty))) (.empty))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 13564586127959) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 34758744513289) (.empty))) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf 30020335840190)
  (.empty)) (.empty)) (.empty))) (.empty)) (.empty)))) (.empty))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 35159319379184)
  (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 33094738076289)
  (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 23523633357693) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 19812562814590) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 106695665914511) (.empty))))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 65797078343475) (.empty))) (.empty)))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 34526191190703) (.empty))) (.node (.empty) (.node (.leaf 135579925417075)
  (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 10594136629365) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 39335241150008) (.empty))) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 23118839809738) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 40218276467850) (.empty))))
  (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 25261178191621) (.empty))))) (.empty)) (.node (.node
  (.empty) (.node (.node (.node (.leaf 46843226949620) (.empty)) (.empty)) (.empty))) (.empty)))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 20759072370023) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node
  (.node (.leaf 73308331615362) (.empty)) (.node (.leaf 71715861257690) (.empty))) (.empty)))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 71109259681539) (.empty))))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15550488692879) (.empty))) (.empty))) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 228152355606598) (.empty))) (.node (.empty) (.node (.leaf 32127062477624)
  (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 23504631390240) (.empty))) (.empty))) (.empty)) (.empty))) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 34506880249439) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty)))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.node (.node (.leaf 28317892758967) (.empty)) (.empty)) (.empty))) (.empty)) (.empty))))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 21826879545750) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  218987818679495) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 41980624453454) (.empty)))
  (.empty))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 74617648190835) (.empty))))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 62501782292354) (.empty))))) (.empty)) (.empty)) (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 10545881105542) (.empty))) (.empty))) (.empty)) (.empty)))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  64388888788281) (.empty))) (.empty))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.node (.node (.leaf 553196527252790) (.empty)) (.empty)) (.empty)))
  (.empty)) (.empty))) (.node (.empty) (.node (.node (.node (.empty) (.node (.node (.node (.leaf
  11115465255982) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 123738516588120) (.empty)))) (.empty)))))))))))

/-- Certificate definition `subTree12Val`. -/
def subTree12Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 39766678500400) (.empty))) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 36529012459457) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 33543163350904) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 28186943004503) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 50803296617967) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 67412222382820) (.empty))))) (.empty))
  (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 16674425544042) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 21343082186921) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  67071193124174) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 9136788901895) (.empty))) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  11966098672271) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  52396195448434) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 14759375353270) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 39345210052856)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 20211411507611) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 29704679823683) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 15332705371274) (.empty))) (.node
  (.empty) (.node (.leaf 20113959471736) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 19280000268939) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.leaf 31296103457984) (.empty))) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 29060089315199)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 106147139093716) (.empty))))) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 53617402784496)
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 181508148289360) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 42400992738830) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 28049577568566) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 31722034638424) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  58906655121040) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 9671384238090) (.empty))) (.node (.empty) (.node
  (.leaf 21356824790851) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 17147384721206) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 24877955624851) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  41968617238097) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 13075217420510) (.empty))) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  12686398391318) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 22539155312151) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 43297555521642) (.empty))))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 21246761441087)
  (.empty))) (.node (.empty) (.node (.leaf 31166752207248) (.empty))))) (.empty)) (.empty))
  (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  69832645536200) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 143831796162184) (.empty))) (.empty)) (.empty))))))))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 16263793847424) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 49948832848838)
  (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 15784456792455) (.empty))) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 27089528048696) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 48352155418526) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 43725021297597) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 25353577694647)
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 65210600554194) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 83906540648624) (.empty)))))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 52321193605397) (.empty))) (.node (.empty) (.node (.leaf 57169844215713)
  (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 27164745459623) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)))))
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  122198987895498) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 23842152009827) (.empty))))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 11191866068106) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 33948886607657) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 82876192749060) (.empty))))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  13874995562732) (.empty))) (.node (.empty) (.node (.leaf 45494834353121) (.empty))))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  28144441708779) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 26794172219100) (.empty))) (.empty)) (.empty)))))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 30386414146839) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 21544352271506) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 33906325318093) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 53214577310214) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 18284999980827) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 154622993091810) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  45995464867353) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 25823121764777) (.empty))) (.node (.empty) (.node
  (.leaf 108709393364588) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 14651733745776) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 51416147805085) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 32559040193996) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 43118177552895) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 20786350481286) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 68440388708657) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  12579133560884) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 201634902120606) (.empty))))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 33052070165572) (.empty))) (.node (.empty) (.node (.leaf 25890429799046) (.empty)))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 20459918324301) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 21310654409601) (.empty))) (.empty))
  (.empty))))))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 13641953227749) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 74268622472089) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 14917544009264) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 30898309694199) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 105605965084296) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 236475749966185) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 12859548269541) (.empty))) (.empty))) (.empty)) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 19754830930462) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 360520905989147) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 15014124703005) (.empty))) (.node
  (.empty) (.node (.leaf 113124893198458) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 15414627200867) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 19588628916912) (.empty))))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 22821051672325) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 58950630535158) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 26328807662500) (.empty))))) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  29179638885630) (.empty))) (.node (.empty) (.node (.leaf 25426666608138) (.empty))))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  39338733851356) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.leaf 47713874674321) (.empty))) (.empty)) (.empty)))))))))
  (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 34073839587766) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 100614343682270) (.empty)))
  (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 66921805181130) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 94572640602138) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 40422933653260) (.empty)) (.empty))
  (.empty))) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 46928623202379) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  90126413456525) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 13934325505223) (.empty))) (.node (.empty) (.node
  (.leaf 35869751010297) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 31239852989308) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 29604888996738) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.empty) (.node (.node (.node (.leaf 71429447079852) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 62248781967242) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 41179173449273) (.empty)))
  (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 22014225879628) (.empty)) (.empty)) (.empty))) (.empty))) (.empty))))
  (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  9947696390802) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 60255496334182) (.empty))))) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 41495178883734) (.empty))) (.node (.empty) (.node (.leaf 59372690379205) (.empty)))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.leaf 22984205981637) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.leaf 33837049159596) (.empty))) (.empty))
  (.empty)))))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 12845884662870) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  244200278448781) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 17682012673596) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 42954404675779)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 79268545840325) (.empty))))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.leaf 54952581212739) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 56228030437607) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 37493672111674) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  30985903924066) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 16792585697716) (.empty))) (.node (.empty) (.node
  (.leaf 30262110476464) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 54170155908497) (.empty)) (.empty)) (.empty)))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 37076834318169) (.empty))) (.empty))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  18480354240116) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 23791879810396) (.empty))) (.empty))) (.empty))
  (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  18293582072001) (.empty)) (.empty)) (.empty))) (.empty))) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  47816873435815) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 30674479464211) (.empty))) (.node (.empty) (.node
  (.leaf 103247918809791) (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.leaf 131448405327462) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  53187338547196) (.empty))) (.empty)) (.empty))))))))) (.node (.node (.node (.node (.empty)
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  28278249826765) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 30011947092406) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 59946063132115)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 61985654457272) (.empty))))) (.empty)) (.node (.node (.empty)
  (.node (.node (.node (.leaf 38563180218150) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 22544760746564) (.empty))))) (.empty)) (.empty)) (.empty))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 44699218571010) (.empty)))
  (.node (.empty) (.node (.leaf 31944921512208) (.empty))))) (.empty)) (.empty)) (.empty)) (.node
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 29821100425740) (.empty))
  (.empty)) (.empty))) (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.node (.empty) (.node (.leaf 15496907870338) (.empty))) (.empty))) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 16451647468532)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 28089440248345) (.empty))))) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 11794729589970)
  (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 19626900555783) (.empty)) (.empty)) (.empty))) (.empty)))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node
  (.leaf 10548417920579) (.empty))) (.empty))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 286322563840706) (.empty)))))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 177710323605758) (.empty))) (.node (.empty) (.node (.leaf 51080990846172)
  (.empty))))) (.empty)) (.empty)) (.empty)) (.node (.node (.empty) (.node (.node (.empty) (.node
  (.node (.node (.leaf 19364424977924) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.empty)
  (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 24255217610574) (.empty))) (.empty))
  (.empty)))))))))))

/-- Certificate definition `subTree13Val`. -/
def subTree13Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 335331864836235) (.empty))))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 104353110147526)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 181862171183325) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 149292678259796) (.empty))))) (.empty)) (.empty)))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 73507767938341)
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 128748230211873)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 187385908243548) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 217176283608523)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 163012911614184) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.node (.leaf 305525858668769) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 173974331658021) (.empty)))
  (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.node (.empty) (.node (.leaf 30702979351602) (.empty))) (.empty))) (.empty)) (.empty)) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 144322232708618)
  (.empty))))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 125672790725625) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 72059113608923)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.leaf 80153008375260) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 77343943568926) (.empty)))))
  (.empty)) (.node (.node (.node (.node (.node (.leaf 429142311401338) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 137279709625672) (.empty))))) (.empty))
  (.node (.node (.empty) (.node (.node (.node (.leaf 39632306774618) (.empty)) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  71660467198125) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 247874585824726) (.empty)))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 312886252522248) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.node (.leaf 115743921763436) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 63881306020500) (.empty)))
  (.empty)) (.empty))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty)
  (.node (.node (.empty) (.node (.leaf 20125038261667) (.empty))) (.empty))) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 219052886218158)
  (.empty))))) (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 85322376100353) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 418590465454053) (.empty))))) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 52685357117860) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 2449447734590335) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  90461484747347) (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf 66989701649895)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node
  (.node (.empty) (.node (.leaf 47371848782758) (.empty))) (.empty)) (.empty)))))))) (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 295410351697703) (.empty))))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 30897631241592) (.empty)))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  41010347092132) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 59814109638462) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 241303156845415)
  (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf 4151569007123925) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 54861250487630) (.empty)))))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf 25836550392017) (.empty)) (.empty))
  (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 49921216596245) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  621514655418904) (.empty))))) (.empty)) (.empty)) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf 24512401589113)
  (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 416333520598760) (.empty))))) (.empty)) (.empty))) (.empty)) (.node
  (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 162924990499937)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 157401574399931)
  (.empty))))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 58828962762365) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.leaf 80691074622122) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 80048281822068)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 93499661220770) (.empty))))) (.empty)) (.node (.node
  (.node (.node (.node (.leaf 56159974091878) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf 99855147636891)
  (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 100053807359728) (.empty))))) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 65546433406091) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 58163066010585) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  40068529751735) (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf
  145951595464986) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  68132382520275) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  29405366736699) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 38728685635650) (.empty)))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 5711099165099782) (.empty))))) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  22849154125068) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 244141785744110) (.empty))))) (.empty)) (.empty)))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  65486334262010) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  171491391493576) (.empty))))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 86296919413006) (.empty)))) (.empty)) (.empty))
  (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 175538395499118) (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf
  105590944058004) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 45783793619549) (.empty))) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 143718929007225) (.empty))))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 46952644613236) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 103181259989380) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 34159799557508) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 124839052612506) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 48728723369453) (.empty))))) (.empty)) (.node (.node (.node (.node (.node
  (.leaf 133247256701197) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 166757978907000) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 31495265729615) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 93508204720439) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 579754397438756) (.empty))))) (.empty)) (.empty)) (.empty))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 82172413040360) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 181133478578778) (.empty)))))
  (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  281922444459300) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 107314445520755) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 85568479431970) (.empty))))) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  29603801673635) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  419792895195028) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 149970455049019) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  1617431219543743) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 251902385870909) (.empty))))) (.empty))
  (.node (.node (.node (.node (.node (.leaf 110499933190080) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty) (.node (.leaf
  159358105441122) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.empty) (.node (.leaf 120874114712696) (.empty))) (.empty)))
  (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  88349805436590) (.empty))))) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 50765881051620) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 144094908112407)
  (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 45588225981938) (.empty))))) (.empty)) (.node (.node (.node (.node
  (.node (.leaf 334669447312828) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 237865946373961) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node
  (.node (.leaf 58195354548190) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 70639266858788) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 2520150391704956) (.empty))))) (.empty)) (.node (.node (.node
  (.node (.node (.leaf 308420692684524) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.empty) (.node (.leaf 38771225281600) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 114993026278630) (.empty)))))
  (.empty)) (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 74251765446013) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 560285923243528) (.empty))))) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 78601695418166) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 334028821378706) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  222514045513463) (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf
  217051518740006) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node
  (.empty) (.node (.node (.node (.empty) (.node (.leaf 89049032910144) (.empty))) (.empty))
  (.empty)))))))) (.node (.node (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 90951023556625) (.empty))))) (.empty)) (.empty))) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 24033204477511) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 178991020523138) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 38552094347941) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf 160124109002781) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 89528852900889) (.empty))))) (.empty)) (.node (.node (.node (.node (.node
  (.leaf 455059279669780) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 104930876953117) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.leaf 52432462443102) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 185705301221377) (.empty))))
  (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 453299939934078) (.empty))))) (.empty)) (.empty)) (.empty)))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty)
  (.node (.leaf 40619271617191) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 434460698393988) (.empty))))) (.empty))
  (.empty))) (.empty)) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 322552834984013) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 111903525500574) (.empty))))) (.empty)) (.empty))) (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 102151306338016) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.leaf 41138226150046) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 274976858896336) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 196282464309840) (.empty)))))
  (.empty)) (.node (.node (.node (.node (.node (.leaf 63236910539626) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 127772282193354) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  159529126641828) (.empty))))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 46372513847178) (.empty)))) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  134166347376610) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.empty) (.node (.node (.node (.leaf 113510643557332) (.empty)) (.empty)) (.empty))) (.empty))))
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  61274604384695) (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf
  575200269998747) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  70345821424919) (.empty))))) (.empty)) (.node (.node (.empty) (.node (.node (.node (.leaf
  49758418734183) (.empty)) (.empty)) (.empty))) (.empty)))) (.empty)) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 43971385041080) (.empty)))) (.empty))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 781803827274999) (.empty))))) (.empty)) (.empty)) (.empty)))))) (.node
  (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.node (.empty) (.node (.leaf
  44968186659964) (.empty))) (.empty))) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 656431231110657) (.empty))))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  192616521856246) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 126266701696840) (.empty))))) (.empty))
  (.node (.node (.node (.node (.node (.leaf 118203186294785) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.empty) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 107714327209421) (.empty))))) (.empty)) (.node
  (.node (.empty) (.node (.node (.node (.leaf 157030933732177) (.empty)) (.empty)) (.empty)))
  (.empty)))) (.empty)) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 193345143142034) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 340735672950570) (.empty)))))
  (.empty)) (.node (.node (.node (.node (.node (.leaf 82585712913957) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node (.empty)
  (.node (.leaf 112568688494567) (.empty))) (.empty)) (.empty)))))))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  76090698917348) (.empty))))) (.empty)) (.empty))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 240808991801247) (.empty)))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.leaf 51138650329241) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  66810274275868) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.empty)
  (.node (.node (.node (.leaf 201847599563003) (.empty)) (.empty)) (.empty))) (.empty)))) (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 80721008109091)
  (.empty))))) (.empty)) (.node (.node (.node (.node (.node (.leaf 245731624250904) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.node (.empty) (.node (.empty) (.node (.node (.node
  (.empty) (.node (.leaf 1305026300013340) (.empty))) (.empty)) (.empty))))))) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.node (.empty) (.node (.node (.node (.leaf
  105754169408140) (.empty)) (.empty)) (.empty))) (.empty)))) (.node (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 490123278104529) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  62879582263951) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 198085051156872) (.empty))))) (.empty))
  (.empty)) (.empty))))))))

/-- Certificate definition `subTree14Val`. -/
def subTree14Val : NatTree :=
  .node (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 36546537661441) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  49009006497246) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 22639658527238) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 80578554681693)
  (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 67681858767124) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 106284590539209) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 69589092807492) (.empty))))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  337785019697980) (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 64968259604132)
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 73122812172706)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 26252860705954) (.empty)))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.leaf 70403327170732) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 131244388501975)
  (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 39927230366742) (.empty))))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 46239863194532) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  114907431751001) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 40203471750021) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 43783065163089) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 134071793632911) (.empty))))) (.empty))
  (.empty))) (.empty))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 67333177611079) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.leaf 37999147296789) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  30809932440873) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  793932745749239) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 93007560166719) (.empty))))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  27544991186676) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 68446508851703) (.empty))))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 48532029289504) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 411367006689833) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 62771098367302)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 196854025814790) (.empty))))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  79896621811252) (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 264117775783967) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.leaf
  77535847889845) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 106086877257442) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  219095965887034) (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 58361685563950) (.empty))))) (.empty))
  (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 23669094974769) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.leaf 116236989467914) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 454253730677070) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 51155694827760) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 54007587671944) (.empty))))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 44627404039492)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))))))) (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  40559305788716) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  66759844779846) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 92083543625520) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  143810305281173) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 33881030526015) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 1047223253420425)
  (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 33187840432435) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.leaf 151095961645087) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 80358073318149) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 59638136569024) (.empty))))) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  99143013880760) (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 57470017740230) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 50230891853054) (.empty)))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.leaf 76682451865533) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 554507480963657)
  (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 42199476464474) (.empty))))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 34256193667301) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  167502828113813) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 73818533171025) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 67865184498629) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 42139573116441) (.empty))))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 142271224169514)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))))) (.node (.node (.node (.node
  (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  94911883499367) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  54795404392327) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 40396362815567) (.empty)))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.leaf 126624472012630) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  104146129315922) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 87251387963294) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 141037806677089)
  (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 36431432788873) (.empty)))) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  45098739901034) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  84142405809336) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  77900543219415) (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 50858648738457) (.empty))))
  (.empty)) (.empty)) (.empty)) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  85370920210804) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  52753345514490) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 150099896991842)
  (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 68257950266533) (.empty))))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 41534021653504) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  69496039069762) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 93382731426734) (.empty))))) (.empty)) (.empty)))
  (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 151804700909086) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 59814965119420) (.empty))))) (.empty))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.node (.node (.leaf 54756025709247)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  55612920176329) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  25144298769872) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 89597454965213)
  (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 14808748294064) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node
  (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 244762997773623) (.empty)))))
  (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 23641133925092) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty)
  (.node (.node (.node (.node (.node (.leaf 68739818634191) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node
  (.empty) (.node (.leaf 91117540209482) (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 74090912568156)
  (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 96144976970327) (.empty)))) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.leaf 32464118363322) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 18858131285071) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node
  (.leaf 60688113473140) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 108164434915769) (.empty))))) (.empty))
  (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 49702976845981) (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node
  (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 156952332239942) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 53206053377220) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 73876764427496) (.empty)))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.leaf 29920778621569) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 73657533820840) (.empty))))) (.empty)) (.empty))) (.empty))))) (.node (.node
  (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  431969455119774) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  28371648224973) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 22254770882947) (.empty)))) (.empty)) (.empty))
  (.node (.node (.node (.node (.node (.leaf 184978405421208) (.empty)) (.empty)) (.empty))
  (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  46339764498688) (.empty))))) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 24780678776424) (.empty)))) (.empty)) (.empty)) (.empty))
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 101822074092133)
  (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 62849457673416) (.empty)))) (.empty)) (.empty)) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  30124400774980) (.empty)))) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 38317396302915)
  (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node (.node (.node (.node (.node
  (.node (.empty) (.node (.empty) (.node (.leaf 62104209988525) (.empty)))) (.empty)) (.empty))
  (.empty)) (.node (.empty) (.node (.node (.node (.node (.node (.leaf 34393746979091) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 152397125709670) (.empty))))) (.empty)) (.empty))))
  (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node
  (.leaf 61380503003628) (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node
  (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 36835952843288) (.empty))))
  (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 45555953136196) (.empty))
  (.empty)) (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 45935767960929) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 190294259854321) (.empty))))) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 31362097016452) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))))))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 26410107549268) (.empty)))) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.leaf 59277485574976) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty)))) (.node (.node (.node (.node (.node (.empty) (.node (.empty)
  (.node (.leaf 27611463508503) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 50456113839108) (.empty))))) (.empty))
  (.empty)))) (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  19355522928351) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 167847790333735) (.empty))))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 21648270576393) (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node
  (.node (.node (.node (.leaf 97095936920485) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  124289706864880) (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node
  (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 51300261511980) (.empty))))) (.empty))
  (.empty))) (.empty)))) (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 98996217760589) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node
  (.node (.empty) (.node (.node (.node (.node (.node (.leaf 51502075536885) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 993479971162553) (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node
  (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 112081662746397)
  (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node (.node (.node
  (.empty) (.node (.empty) (.node (.leaf 17746939651793) (.empty)))) (.empty)) (.empty)) (.node
  (.node (.node (.node (.node (.leaf 757206816578170) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf
  105431201377286) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  37208977867869) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.empty))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  32110949053800) (.empty))))) (.empty)) (.empty))) (.node (.node (.empty) (.node (.node (.node
  (.node (.node (.leaf 40248844133150) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty)))))) (.node (.node (.node (.node (.node (.empty) (.node (.node (.node (.node (.empty)
  (.node (.empty) (.node (.leaf 30544604640695) (.empty)))) (.empty)) (.empty)) (.node (.node
  (.node (.node (.node (.leaf 249299606340184) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))))
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 17811384656292)
  (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf 129730019516482)
  (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty) (.node (.empty)
  (.node (.empty) (.node (.leaf 70935793957103) (.empty))))) (.empty)) (.empty)))) (.node (.node
  (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf
  90677664312613) (.empty))))) (.empty)) (.empty))) (.empty))) (.node (.node (.node (.node (.node
  (.node (.node (.empty) (.node (.empty) (.node (.leaf 20420459211171) (.empty)))) (.empty))
  (.empty)) (.node (.node (.node (.node (.node (.leaf 169955186265464) (.empty)) (.empty))
  (.empty)) (.empty)) (.empty))) (.empty)) (.node (.node (.node (.node (.node (.empty) (.node
  (.empty) (.node (.leaf 35134611945916) (.empty)))) (.empty)) (.empty)) (.node (.node (.node
  (.node (.node (.leaf 31651459908617) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))
  (.empty))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 43898015681954) (.empty))))) (.empty)) (.empty))) (.empty)))) (.node (.node (.node
  (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node (.leaf 43884125488692)
  (.empty)))) (.empty)) (.empty)) (.empty)) (.node (.empty) (.node (.node (.node (.node (.node
  (.leaf 37373344878360) (.empty)) (.empty)) (.empty)) (.empty)) (.empty)))) (.node (.empty)
  (.node (.node (.node (.empty) (.node (.empty) (.node (.empty) (.node (.leaf 221750270355361)
  (.empty))))) (.empty)) (.empty)))) (.node (.node (.empty) (.node (.node (.node (.empty) (.node
  (.empty) (.node (.empty) (.node (.leaf 202864524355776) (.empty))))) (.empty)) (.empty)))
  (.empty))) (.node (.node (.node (.node (.node (.node (.node (.empty) (.node (.empty) (.node
  (.leaf 15613891743235) (.empty)))) (.empty)) (.empty)) (.node (.node (.node (.node (.node (.leaf
  94833094244616) (.empty)) (.empty)) (.empty)) (.empty)) (.empty))) (.node (.node (.node (.empty)
  (.node (.empty) (.node (.empty) (.node (.leaf 171892304895772) (.empty))))) (.empty)) (.empty)))
  (.empty)) (.node (.node (.empty) (.node (.node (.node (.empty) (.node (.empty) (.node (.empty)
  (.node (.leaf 33780671109380) (.empty))))) (.empty)) (.empty))) (.node (.node (.empty) (.node
  (.node (.node (.node (.node (.leaf 23884775317744) (.empty)) (.empty)) (.empty)) (.empty))
  (.empty))) (.empty))))))))

end Papers.arxiv_2110_07264
