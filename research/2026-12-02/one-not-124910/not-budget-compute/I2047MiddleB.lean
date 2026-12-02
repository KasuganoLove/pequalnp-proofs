import I2047DirectChunksBase

namespace PEqualNP.Research.I2047MiddleB
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.I2047DirectChunks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

deriving instance DecidableEq for W
deriving instance DecidableEq for St
def n0 : Nat := (Nat.shiftLeft 17178820671 64 + 18446744073441116160)
def n1 : Nat := (Nat.shiftLeft (Nat.shiftLeft 17155095 64 + 1178889156148074256) 64 + 6647718794554183772)
def n2 : Nat := (Nat.shiftLeft 12787384367 64 + 11799025278955552768)
def n3 : Nat := (Nat.shiftLeft (Nat.shiftLeft 17155095 64 + 1178889164544022319) 64 + 11799025279024173148)
def n4 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4 64 + 281474993750016) 64 + 0) 64 + 4611686293305294852) 64 + 0)
def n5 : Nat := (Nat.shiftLeft 4611686018427387840 64 + 16383)
def n6 : Nat := (Nat.shiftLeft (Nat.shiftLeft 14697345 64 + 1009993861570986254) 64 + 304011530238758404)
def n7 : Nat := (Nat.shiftLeft 3601692156856401600 64 + 12795)
def n8 : Nat := (Nat.shiftLeft (Nat.shiftLeft 14697345 64 + 3601692156856401614) 64 + 304011530238767611)
def n9 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4 64 + 1152921573326323712) 64 + 0) 64 + 0) 64 + 0)
def n10 : Nat := (Nat.shiftLeft 4611404543451725760 64 + 16383)
def n11 : Nat := (Nat.shiftLeft (Nat.shiftLeft 2113665 64 + 145249953336295682) 64 + 290499906672591364)
def n12 : Nat := (Nat.shiftLeft 4466163455468994240 64 + 15867)
def n13 : Nat := (Nat.shiftLeft (Nat.shiftLeft 2113665 64 + 4466172320822558402) 64 + 290499906672606715)
def n14 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4 64 + 1152925972463353920) 64 + 4573968371548160) 64 + 72057598332895232) 64 + 0)
def n15 : Nat := (Nat.shiftLeft (Nat.shiftLeft 12288 64 + 13835902531755049152) 64 + 216185977058672643)
def n16 : Nat := (Nat.shiftLeft (Nat.shiftLeft 12288 64 + 13835902531755049152) 64 + 216190373494472700)
def n17 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 285873023225856 64 + 292733992963146752) 64 + 1126174784749568) 64 + 16777216)
def n18 : Nat := (Nat.shiftLeft 1048512 64 + 0)
def n19 : Nat := (Nat.shiftLeft (Nat.shiftLeft 1966200 64 + 135116235661670401) 64 + 16143012255678071264)
def n20 : Nat := (Nat.shiftLeft 1017792 64 + 0)
def n21 : Nat := (Nat.shiftLeft (Nat.shiftLeft 1966200 64 + 135116235662657473) 64 + 16143012255678071264)
def n22 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 18014399600263233 64 + 70386192548864) 64 + 72075190586048768) 64 + 1153202979583561728)
def n23 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67108863 64 + 18446462598732840960) 64 + 0)
def n24 : Nat := (Nat.shiftLeft (Nat.shiftLeft 50334720 64 + 3458975632938762288) 64 + 54046494264668160)
def n25 : Nat := (Nat.shiftLeft (Nat.shiftLeft 16774143 64 + 14987698084912300032) 64 + 0)
def n26 : Nat := (Nat.shiftLeft (Nat.shiftLeft 16774143 64 + 14987909204030521392) 64 + 54046494264668160)
def n27 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4466765987840 64 + 71468259999744) 64 + 4611686022790512640) 64 + 69793218561)
def n28 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4095 64 + 13835058055282163712) 64 + 72053196259835904)
def n29 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4325640 64 + 297255718455674884) 64 + 2310487629814563872)
def n30 : Nat := (Nat.shiftLeft (Nat.shiftLeft 3831 64 + 13835058055282163712) 64 + 67408859126808576)
def n31 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4329207 64 + 14132313773737838596) 64 + 2373252151808345120)
def n32 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 18014399583490049 64 + 0) 64 + 1143492092903680) 64 + 68719476736)
def n33 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67104768 64 + 281457796841535) 64 + 18374686479671623680)
def n34 : Nat := (Nat.shiftLeft (Nat.shiftLeft 528416 64 + 4647998506761461824) 64 + 9295997013522923649)
def n35 : Nat := (Nat.shiftLeft (Nat.shiftLeft 66576384 64 + 279241593716799) 64 + 9079256848778919936)
def n36 : Nat := (Nat.shiftLeft (Nat.shiftLeft 66576416 64 + 4648275532152053887) 64 + 9079824231409139841)
def n37 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 1171217378093039681 64 + 288231475931776016) 64 + 0) 64 + 18300272606445568)
def n38 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4095 64 + 13835058055283212224) 64 + 72053196259835904)
def n39 : Nat := (Nat.shiftLeft (Nat.shiftLeft 6160760 64 + 423364205073233925) 64 + 16147516130200126944)
def n40 : Nat := (Nat.shiftLeft (Nat.shiftLeft 3719 64 + 13835058055283115968) 64 + 65438534282493952)
def n41 : Nat := (Nat.shiftLeft (Nat.shiftLeft 6164103 64 + 14258422260356253637) 64 + 16206340002505278944)
def n42 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 18014399583485953 64 + 0) 64 + 17592186044672) 64 + 0)
def n43 : Nat := (Nat.shiftLeft 63 64 + 18446739675663040512)
def n44 : Nat := (Nat.shiftLeft (Nat.shiftLeft 114695 64 + 7881780413597440) 64 + 2017735785880944668)
def n45 : Nat := (Nat.shiftLeft 63 64 + 16429003897298747392)
def n46 : Nat := (Nat.shiftLeft (Nat.shiftLeft 114695 64 + 7881780413597503) 64 + 16429003904815398940)
def n47 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4 64 + 1153202980674338881) 64 + 4503599627370496) 64 + 4684869787250081796) 64 + 18014398509744128)
def n48 : Nat := (Nat.shiftLeft 17178820608 64 + 4397778075648)
def n49 : Nat := (Nat.shiftLeft (Nat.shiftLeft 17073170 64 + 1173259312995504656) 64 + 5206478947496366152)
def n50 : Nat := (Nat.shiftLeft 12808355840 64 + 3278939095040)
def n51 : Nat := (Nat.shiftLeft (Nat.shiftLeft 17073170 64 + 1173259321433395728) 64 + 5206481107596480584)
def n52 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4 64 + 285941759741952) 64 + 288301861860081680) 64 + 4611686293373452292) 64 + 1152921504606847040)
def n53 : Nat := (Nat.shiftLeft 17179869120 64 + 4397778075648)
def n54 : Nat := (Nat.shiftLeft (Nat.shiftLeft 18777210 64 + 1290360050568952337) 64 + 16737523692589421032)
def n55 : Nat := (Nat.shiftLeft 12372903360 64 + 3167269945344)
def n56 : Nat := (Nat.shiftLeft (Nat.shiftLeft 18777210 64 + 1290360058134889937) 64 + 16737525629351236072)
def n57 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 17039360 64 + 70386192547840) 64 + 67108864) 64 + 1152921504606846976)
def n58 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67104768 64 + 281457797890047) 64 + 18374686479671623680)
def n59 : Nat := (Nat.shiftLeft (Nat.shiftLeft 1970296 64 + 4747083746246686785) 64 + 16215074248030962145)
def n60 : Nat := (Nat.shiftLeft (Nat.shiftLeft 65134592 64 + 273194280781758) 64 + 2161727821137838080)
def n61 : Nat := (Nat.shiftLeft (Nat.shiftLeft 65134712 64 + 4747348677010360254) 64 + 2163843410635014625)
def n62 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 18014398509482049 64 + 268436480) 64 + 0) 64 + 281474976710656)
def n63 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67108863 64 + 18446462615911661568) 64 + 4397778075648)
def n64 : Nat := (Nat.shiftLeft (Nat.shiftLeft 50629650 64 + 3479243068288012848) 64 + 5242509943672811592)
def n65 : Nat := (Nat.shiftLeft (Nat.shiftLeft 16479213 64 + 14967431890807554048) 64 + 1079915839488)
def n66 : Nat := (Nat.shiftLeft (Nat.shiftLeft 16479213 64 + 14967644233991459376) 64 + 5242507705726414920)
def n67 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 4466765987840 64 + 71468259999744) 64 + 4611686018495545344) 64 + 0)
def n68 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67108863 64 + 13835339513079005247) 64 + 18446739675931459584)
def n69 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4854056 64 + 4945254225217136708) 64 + 11606484643337487521)
def n70 : Nat := (Nat.shiftLeft (Nat.shiftLeft 62254807 64 + 9223633136506634299) 64 + 6840255350689988608)
def n71 : Nat := (Nat.shiftLeft (Nat.shiftLeft 62254807 64 + 9557180985151400059) 64 + 6840255668786005153)
def n72 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 18014398509481985 64 + 0) 64 + 0) 64 + 0)
def n73 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67108863 64 + 13835058055282163775) 64 + 18446744073709535232)
def n74 : Nat := (Nat.shiftLeft (Nat.shiftLeft 52411518 64 + 17436750212138565361) 64 + 18142732543470793211)
def n75 : Nat := (Nat.shiftLeft (Nat.shiftLeft 14697345 64 + 14) 64 + 304011530238754816)
def n76 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67108863 64 + 18446744073709551615) 64 + 18446739675663040512)
def n77 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67096575 64 + 4610841541954502463) 64 + 18230558096650878972)
def n78 : Nat := (Nat.shiftLeft (Nat.shiftLeft 12288 64 + 13835902531755049152) 64 + 216185976253317120)
def n79 : Nat := (Nat.shiftLeft (Nat.shiftLeft 67104768 64 + 4611686018427387903) 64 + 18374690877449715711)
def n80 : Nat := (Nat.shiftLeft (Nat.shiftLeft 62783223 64 + 18149488355253876731) 64 + 16136256443894987743)
def n81 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4325376 64 + 297255718455674884) 64 + 2305843292681536544)
def n82 : Nat := (Nat.shiftLeft (Nat.shiftLeft 4095 64 + 18446462615912710080) 64 + 72057594037927935)
def n83 : Nat := (Nat.shiftLeft (Nat.shiftLeft 66580447 64 + 13798745566948089791) 64 + 9150747060186627966)
def n84 : Nat := (Nat.shiftLeft (Nat.shiftLeft 32 64 + 4647996290558337088) 64 + 567382630219905)
def n85 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 138 64 + 2946350487270205538) 64 + 9955315339277535784) 64 + 11566959495793369478) 64 + 1756832768924452896)
def n86 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 138 64 + 2928336087686715489) 64 + 9955315339277535784) 64 + 11565816003700465798) 64 + 1756832700204976160)
def n87 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 138 64 + 1775133109177165857) 64 + 9667083863345759768) 64 + 11566959495793369478) 64 + 1738532496318007328)
def n88 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 138 64 + 1757118709593675808) 64 + 9667083863345759768) 64 + 11565816003700465798) 64 + 1738532427598530592)
def n89 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 134 64 + 1793428913943881826) 64 + 9955315339277535784) 64 + 11566959495793369478) 64 + 1756832768924452896)
def n90 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 130 64 + 640507340617558114) 64 + 9955315339277535784) 64 + 11566959495793369478) 64 + 1756832768924452896)
def n91 : Nat := (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft (Nat.shiftLeft 138 64 + 2946064614246979682) 64 + 9662581346314389032) 64 + 11565833321008619910) 64 + 1756832768907675680)
def w0 : W := ⟨68176836,n0,n1,n2,n3,n4,0,n4⟩
def w1 : W := ⟨29102145,n5,n6,n7,n8,n9,0,n9⟩
def w2 : W := ⟨17043521,n10,n11,n12,n13,n14,0,n14⟩
def w3 : W := ⟨47,4398046511103,n15,4397241155580,n16,n17,0,n17⟩
def w4 : W := ⟨192512,n18,n19,n20,n21,n22,0,n22⟩
def w5 : W := ⟨788529152,n23,n24,n25,n26,n27,0,n27⟩
def w6 : W := ⟨34087042,n28,n29,n30,n31,n32,0,n32⟩
def w7 : W := ⟨136348168,n33,n34,n35,n36,n37,0,n37⟩
def w8 : W := ⟨34271362,n38,n39,n40,n41,n42,0,n42⟩
def w9 : W := ⟨3008,n43,n44,n45,n46,n47,0,n47⟩
def w10 : W := ⟨68174084,n48,n49,n50,n51,n52,0,n52⟩
def w11 : W := ⟨68350212,n53,n54,n55,n56,n57,0,n57⟩
def w12 : W := ⟨136507912,n58,n59,n60,n61,n62,0,n62⟩
def w13 : W := ⟨789594372,n63,n64,n65,n66,n67,0,n67⟩
def w14 : W := ⟨170435210,n68,n69,n70,n71,n72,0,n72⟩
def w15 : W := ⟨771943342,n73,n74,n75,n8,0,n9,n9⟩
def w16 : W := ⟨801045440,n76,n77,n78,n16,0,n17,n17⟩
def w17 : W := ⟨766958445,n79,n80,n81,n31,0,n32,n32⟩
def w18 : W := ⟨664697319,n82,n83,n84,n36,0,n37,n37⟩
def fixedStates : List (Nat × St) := [
  ⟨1,⟨68176836,n85,[w0,w1,w2,w3,w4,w5,w6,w7]⟩⟩,
  ⟨1,⟨34271362,n85,[w8,w1,w2,w3,w9,w5,w10,w7]⟩⟩,
  ⟨1,⟨34271362,n86,[w8,w6,w1,w2,w3,w9,w5,w10,w7]⟩⟩,
  ⟨1,⟨68350212,n85,[w11,w1,w2,w3,w9,w5,w6,w7]⟩⟩,
  ⟨1,⟨136507912,n85,[w12,w1,w2,w3,w9,w5,w6,w10]⟩⟩,
  ⟨1,⟨136507912,n87,[w12,w7,w1,w2,w3,w9,w5,w6,w10]⟩⟩,
  ⟨1,⟨789594372,n85,[w13,w1,w2,w3,w9,w4,w6,w7]⟩⟩,
  ⟨1,⟨170435210,n88,[w14,w6,w7,w1,w2,w3,w9,w4,w5,w10]⟩⟩,
  ⟨0,⟨771943342,n89,[w15,w2,w3,w9,w4,w5,w6,w10,w7]⟩⟩,
  ⟨0,⟨771943342,n90,[w15,w1,w2,w3,w9,w4,w5,w6,w10,w7]⟩⟩,
  ⟨0,⟨801045440,n91,[w16,w1,w2,w9,w4,w5,w6,w10,w7]⟩⟩,
  ⟨0,⟨766958445,n86,[w17,w1,w2,w3,w9,w4,w5,w10,w7]⟩⟩,
  ⟨0,⟨664697319,n87,[w18,w1,w2,w3,w9,w4,w5,w6,w10]⟩⟩]

theorem states_checked : (statesR_1_29.drop 13).take 13 = fixedStates := by
  decide +kernel

theorem fixed_search : fixedStates.all (PEqualNP.Research.I2047DirectChunks.refuted 9) = true := by
  decide +kernel

theorem refuted :
    ((statesR_1_29.drop 13).take 13).all (PEqualNP.Research.I2047DirectChunks.refuted 9) = true :=
  (congrArg (fun ss => ss.all (PEqualNP.Research.I2047DirectChunks.refuted 9)) states_checked).trans fixed_search

end PEqualNP.Research.I2047MiddleB
