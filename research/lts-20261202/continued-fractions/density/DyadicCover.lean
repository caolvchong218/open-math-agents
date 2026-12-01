import ProgressionVerifier

namespace A336344EvenCover
open A336344Cert

def rows0 : List Progression := [
  ⟨38,2048,⟨1,2,-16⟩,[1, 5]⟩,
  ⟨166,2048,⟨1,2,-16⟩,[3, 7]⟩,
  ⟨358,2048,⟨1,2,16⟩,[13]⟩,
  ⟨390,2048,⟨1,2,16⟩,[23, 9]⟩,
  ⟨486,2048,⟨1,2,16⟩,[5]⟩,
  ⟨614,2048,⟨1,2,16⟩,[13]⟩,
  ⟨1542,2048,⟨1,2,16⟩,[5]⟩,
  ⟨1830,2048,⟨1,2,-16⟩,[23]⟩,
  ⟨1958,2048,⟨1,2,16⟩,[9]⟩,
  ⟨646,16384,⟨1,2,-32⟩,[7, 21]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows0_checked : rows0.all Progression.verify = true := by decide +kernel

def rows1 : List Progression := [
  ⟨838,16384,⟨1,2,32⟩,[13, 29]⟩,
  ⟨1350,16384,⟨1,2,32⟩,[17, 3]⟩,
  ⟨1670,16384,⟨1,2,-32⟩,[53, 5]⟩,
  ⟨2630,16384,⟨1,2,32⟩,[33]⟩,
  ⟨3142,16384,⟨1,2,32⟩,[5]⟩,
  ⟨3718,16384,⟨1,2,-32⟩,[49, 9]⟩,
  ⟨4422,16384,⟨1,2,32⟩,[25]⟩,
  ⟨4678,16384,⟨1,2,32⟩,[93]⟩,
  ⟨4934,16384,⟨1,2,32⟩,[7]⟩,
  ⟨5510,16384,⟨1,2,32⟩,[7, 19]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows1_checked : rows1.all Progression.verify = true := by decide +kernel

def rows2 : List Progression := [
  ⟨6214,16384,⟨1,2,32⟩,[3]⟩,
  ⟨6982,16384,⟨1,2,32⟩,[19]⟩,
  ⟨7110,16384,⟨1,2,32⟩,[13, 3]⟩,
  ⟨7846,16384,⟨1,2,32⟩,[7]⟩,
  ⟨8198,16384,⟨1,2,-32⟩,[9]⟩,
  ⟨8902,16384,⟨1,2,-32⟩,[15]⟩,
  ⟨9638,16384,⟨1,2,-32⟩,[7]⟩,
  ⟨9926,16384,⟨1,2,32⟩,[17]⟩,
  ⟨10246,16384,⟨1,2,-32⟩,[3]⟩,
  ⟨12102,16384,⟨1,2,-32⟩,[13]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows2_checked : rows2.all Progression.verify = true := by decide +kernel

def rows3 : List Progression := [
  ⟨12550,16384,⟨1,2,-32⟩,[3]⟩,
  ⟨12806,16384,⟨1,2,32⟩,[9, 19]⟩,
  ⟨13318,16384,⟨1,2,-32⟩,[39]⟩,
  ⟨14854,16384,⟨1,2,-32⟩,[3]⟩,
  ⟨16198,16384,⟨1,2,32⟩,[27]⟩,
  ⟨230,131072,⟨1,2,64⟩,[7, 15]⟩,
  ⟨934,131072,⟨1,2,64⟩,[11, 89]⟩,
  ⟨2278,131072,⟨1,2,64⟩,[47, 41]⟩,
  ⟨2694,131072,⟨1,2,64⟩,[17, 13]⟩,
  ⟨3942,131072,⟨1,2,-64⟩,[5, 15]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows3_checked : rows3.all Progression.verify = true := by decide +kernel

def rows4 : List Progression := [
  ⟨5126,131072,⟨1,2,64⟩,[13]⟩,
  ⟨5894,131072,⟨1,2,-64⟩,[13, 3]⟩,
  ⟨6886,131072,⟨1,2,64⟩,[5, 17]⟩,
  ⟨7142,131072,⟨1,2,64⟩,[5, 7]⟩,
  ⟨7654,131072,⟨1,2,-64⟩,[3, 43]⟩,
  ⟨8166,131072,⟨1,2,-64⟩,[55, 37]⟩,
  ⟨8710,131072,⟨1,2,64⟩,[63]⟩,
  ⟨9094,131072,⟨1,2,64⟩,[3, 43]⟩,
  ⟨9350,131072,⟨1,2,64⟩,[57, 3]⟩,
  ⟨9702,131072,⟨1,2,-64⟩,[13, 15]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows4_checked : rows4.all Progression.verify = true := by decide +kernel

def rows5 : List Progression := [
  ⟨10214,131072,⟨1,2,-64⟩,[7, 3]⟩,
  ⟨11398,131072,⟨1,2,-64⟩,[3, 29]⟩,
  ⟨12038,131072,⟨1,2,-64⟩,[67, 51]⟩,
  ⟨12262,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨13798,131072,⟨1,2,-64⟩,[23]⟩,
  ⟨13926,131072,⟨1,2,-64⟩,[19, 9]⟩,
  ⟨13958,131072,⟨1,2,64⟩,[69, 3]⟩,
  ⟨14598,131072,⟨1,2,-64⟩,[53, 39]⟩,
  ⟨15334,131072,⟨1,2,-64⟩,[19]⟩,
  ⟨16358,131072,⟨1,2,64⟩,[17, 19]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows5_checked : rows5.all Progression.verify = true := by decide +kernel

def rows6 : List Progression := [
  ⟨17062,131072,⟨1,2,-64⟩,[9, 55]⟩,
  ⟨17126,131072,⟨1,2,64⟩,[17, 3]⟩,
  ⟨17318,131072,⟨1,2,64⟩,[13, 7]⟩,
  ⟨17542,131072,⟨1,2,-64⟩,[5, 55]⟩,
  ⟨17830,131072,⟨1,2,64⟩,[63, 17]⟩,
  ⟨17894,131072,⟨1,2,64⟩,[7, 7]⟩,
  ⟨18022,131072,⟨1,2,-64⟩,[3, 31]⟩,
  ⟨18694,131072,⟨1,2,-64⟩,[15, 7]⟩,
  ⟨18854,131072,⟨1,2,64⟩,[5, 3]⟩,
  ⟨19718,131072,⟨1,2,-64⟩,[23]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows6_checked : rows6.all Progression.verify = true := by decide +kernel

def rows7 : List Progression := [
  ⟨20230,131072,⟨1,2,-64⟩,[69]⟩,
  ⟨20710,131072,⟨1,2,64⟩,[29, 13]⟩,
  ⟨21254,131072,⟨1,2,-64⟩,[5]⟩,
  ⟨21862,131072,⟨1,2,64⟩,[57, 49]⟩,
  ⟨22630,131072,⟨1,2,-64⟩,[3, 37]⟩,
  ⟨23910,131072,⟨1,2,64⟩,[41, 29]⟩,
  ⟨24678,131072,⟨1,2,-64⟩,[11, 71]⟩,
  ⟨24870,131072,⟨1,2,64⟩,[17]⟩,
  ⟨25574,131072,⟨1,2,-64⟩,[15]⟩,
  ⟨25606,131072,⟨1,2,64⟩,[13]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows7_checked : rows7.all Progression.verify = true := by decide +kernel

def rows8 : List Progression := [
  ⟨26342,131072,⟨1,2,64⟩,[5, 3]⟩,
  ⟨26598,131072,⟨1,2,-64⟩,[19]⟩,
  ⟨27910,131072,⟨1,2,-64⟩,[13]⟩,
  ⟨28646,131072,⟨1,2,-64⟩,[9]⟩,
  ⟨29478,131072,⟨1,2,64⟩,[91]⟩,
  ⟨29606,131072,⟨1,2,64⟩,[27, 39]⟩,
  ⟨30470,131072,⟨1,2,-64⟩,[9]⟩,
  ⟨31494,131072,⟨1,2,-64⟩,[61]⟩,
  ⟨33286,131072,⟨1,2,64⟩,[3]⟩,
  ⟨34214,131072,⟨1,2,64⟩,[13, 5]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows8_checked : rows8.all Progression.verify = true := by decide +kernel

def rows9 : List Progression := [
  ⟨34278,131072,⟨1,2,64⟩,[47, 11]⟩,
  ⟨35238,131072,⟨1,2,64⟩,[23, 9]⟩,
  ⟨35750,131072,⟨1,2,64⟩,[27, 19]⟩,
  ⟨36454,131072,⟨1,2,-64⟩,[3, 43]⟩,
  ⟨37286,131072,⟨1,2,64⟩,[5, 3]⟩,
  ⟨37510,131072,⟨1,2,64⟩,[41]⟩,
  ⟨37638,131072,⟨1,2,64⟩,[7, 19]⟩,
  ⟨38022,131072,⟨1,2,64⟩,[19]⟩,
  ⟨38502,131072,⟨1,2,-64⟩,[11, 7]⟩,
  ⟨38534,131072,⟨1,2,-64⟩,[11, 99]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows9_checked : rows9.all Progression.verify = true := by decide +kernel

def rows10 : List Progression := [
  ⟨38886,131072,⟨1,2,64⟩,[5, 21]⟩,
  ⟨39046,131072,⟨1,2,64⟩,[3]⟩,
  ⟨39174,131072,⟨1,2,-64⟩,[17]⟩,
  ⟨39430,131072,⟨1,2,64⟩,[7]⟩,
  ⟨40198,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨41062,131072,⟨1,2,-64⟩,[3, 17]⟩,
  ⟨42086,131072,⟨1,2,-64⟩,[5, 17]⟩,
  ⟨42630,131072,⟨1,2,-64⟩,[13, 17]⟩,
  ⟨43878,131072,⟨1,2,-64⟩,[13, 17]⟩,
  ⟨44006,131072,⟨1,2,-64⟩,[31]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows10_checked : rows10.all Progression.verify = true := by decide +kernel

def rows11 : List Progression := [
  ⟨44326,131072,⟨1,2,64⟩,[51]⟩,
  ⟨45126,131072,⟨1,2,64⟩,[53]⟩,
  ⟨45190,131072,⟨1,2,64⟩,[17]⟩,
  ⟨46054,131072,⟨1,2,64⟩,[5, 31]⟩,
  ⟨46726,131072,⟨1,2,-64⟩,[19, 37]⟩,
  ⟨48262,131072,⟨1,2,-64⟩,[3, 13]⟩,
  ⟨48550,131072,⟨1,2,64⟩,[3]⟩,
  ⟨48774,131072,⟨1,2,-64⟩,[25, 31]⟩,
  ⟨49158,131072,⟨1,2,64⟩,[13]⟩,
  ⟨49574,131072,⟨1,2,64⟩,[19]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows11_checked : rows11.all Progression.verify = true := by decide +kernel

def rows12 : List Progression := [
  ⟨50086,131072,⟨1,2,64⟩,[5]⟩,
  ⟨50438,131072,⟨1,2,-64⟩,[9]⟩,
  ⟨50662,131072,⟨1,2,64⟩,[9, 41]⟩,
  ⟨51622,131072,⟨1,2,64⟩,[27]⟩,
  ⟨51846,131072,⟨1,2,-64⟩,[25, 11]⟩,
  ⟨52134,131072,⟨1,2,64⟩,[49]⟩,
  ⟨52230,131072,⟨1,2,64⟩,[23]⟩,
  ⟨52646,131072,⟨1,2,64⟩,[13]⟩,
  ⟨53094,131072,⟨1,2,64⟩,[25]⟩,
  ⟨53510,131072,⟨1,2,64⟩,[29, 25]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows12_checked : rows12.all Progression.verify = true := by decide +kernel

def rows13 : List Progression := [
  ⟨53894,131072,⟨1,2,64⟩,[77]⟩,
  ⟨54022,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨54566,131072,⟨1,2,64⟩,[9]⟩,
  ⟨55526,131072,⟨1,2,64⟩,[7, 7]⟩,
  ⟨56326,131072,⟨1,2,64⟩,[3]⟩,
  ⟨57318,131072,⟨1,2,64⟩,[29, 7]⟩,
  ⟨59014,131072,⟨1,2,-64⟩,[7, 5]⟩,
  ⟨59142,131072,⟨1,2,-64⟩,[5]⟩,
  ⟨59654,131072,⟨1,2,-64⟩,[5]⟩,
  ⟨59910,131072,⟨1,2,64⟩,[113]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows13_checked : rows13.all Progression.verify = true := by decide +kernel

def rows14 : List Progression := [
  ⟨60070,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨60678,131072,⟨1,2,-64⟩,[23]⟩,
  ⟨61062,131072,⟨1,2,64⟩,[31]⟩,
  ⟨61190,131072,⟨1,2,64⟩,[13, 3]⟩,
  ⟨61286,131072,⟨1,2,64⟩,[5]⟩,
  ⟨62438,131072,⟨1,2,-64⟩,[37]⟩,
  ⟨62566,131072,⟨1,2,-64⟩,[33]⟩,
  ⟨64262,131072,⟨1,2,-64⟩,[13]⟩,
  ⟨64486,131072,⟨1,2,64⟩,[5]⟩,
  ⟨64614,131072,⟨1,2,-64⟩,[13]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows14_checked : rows14.all Progression.verify = true := by decide +kernel

def rows15 : List Progression := [
  ⟨64870,131072,⟨1,2,64⟩,[19]⟩,
  ⟨66662,131072,⟨1,2,-64⟩,[7]⟩,
  ⟨68006,131072,⟨1,2,64⟩,[49]⟩,
  ⟨68582,131072,⟨1,2,64⟩,[9]⟩,
  ⟨68742,131072,⟨1,2,64⟩,[5]⟩,
  ⟨69766,131072,⟨1,2,-64⟩,[17, 191]⟩,
  ⟨70054,131072,⟨1,2,64⟩,[5]⟩,
  ⟨70150,131072,⟨1,2,64⟩,[3]⟩,
  ⟨70502,131072,⟨1,2,64⟩,[23]⟩,
  ⟨70918,131072,⟨1,2,64⟩,[13]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows15_checked : rows15.all Progression.verify = true := by decide +kernel

def rows16 : List Progression := [
  ⟨71078,131072,⟨1,2,64⟩,[23]⟩,
  ⟨71270,131072,⟨1,2,-64⟩,[61]⟩,
  ⟨71334,131072,⟨1,2,-64⟩,[13]⟩,
  ⟨72198,131072,⟨1,2,64⟩,[23]⟩,
  ⟨73190,131072,⟨1,2,64⟩,[17]⟩,
  ⟨73318,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨75014,131072,⟨1,2,-64⟩,[9]⟩,
  ⟨75238,131072,⟨1,2,64⟩,[15]⟩,
  ⟨75750,131072,⟨1,2,64⟩,[13]⟩,
  ⟨75910,131072,⟨1,2,64⟩,[3]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows16_checked : rows16.all Progression.verify = true := by decide +kernel

def rows17 : List Progression := [
  ⟨76070,131072,⟨1,2,64⟩,[7]⟩,
  ⟨76294,131072,⟨1,2,64⟩,[11]⟩,
  ⟨77798,131072,⟨1,2,64⟩,[27]⟩,
  ⟨77926,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨79622,131072,⟨1,2,-64⟩,[15]⟩,
  ⟨79718,131072,⟨1,2,64⟩,[9]⟩,
  ⟨79846,131072,⟨1,2,64⟩,[31]⟩,
  ⟨79974,131072,⟨1,2,-64⟩,[7]⟩,
  ⟨80870,131072,⟨1,2,64⟩,[27]⟩,
  ⟨81382,131072,⟨1,2,-64⟩,[3]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows17_checked : rows17.all Progression.verify = true := by decide +kernel

def rows18 : List Progression := [
  ⟨82918,131072,⟨1,2,64⟩,[19]⟩,
  ⟨83046,131072,⟨1,2,-64⟩,[19]⟩,
  ⟨83302,131072,⟨1,2,64⟩,[25]⟩,
  ⟨83430,131072,⟨1,2,-64⟩,[59]⟩,
  ⟨84070,131072,⟨1,2,-64⟩,[37]⟩,
  ⟨84614,131072,⟨1,2,-64⟩,[15, 5]⟩,
  ⟨84742,131072,⟨1,2,-64⟩,[5]⟩,
  ⟨84966,131072,⟨1,2,64⟩,[11]⟩,
  ⟨86790,131072,⟨1,2,64⟩,[23]⟩,
  ⟨86950,131072,⟨1,2,64⟩,[9]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows18_checked : rows18.all Progression.verify = true := by decide +kernel

def rows19 : List Progression := [
  ⟨87654,131072,⟨1,2,-64⟩,[5]⟩,
  ⟨88998,131072,⟨1,2,64⟩,[19]⟩,
  ⟨89094,131072,⟨1,2,64⟩,[55]⟩,
  ⟨89862,131072,⟨1,2,64⟩,[25]⟩,
  ⟨89990,131072,⟨1,2,64⟩,[11, 3]⟩,
  ⟨90374,131072,⟨1,2,64⟩,[7]⟩,
  ⟨90758,131072,⟨1,2,-64⟩,[21, 9]⟩,
  ⟨91622,131072,⟨1,2,64⟩,[39]⟩,
  ⟨92582,131072,⟨1,2,64⟩,[53]⟩,
  ⟨92902,131072,⟨1,2,64⟩,[3, 37]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows19_checked : rows19.all Progression.verify = true := by decide +kernel

def rows20 : List Progression := [
  ⟨93670,131072,⟨1,2,64⟩,[11]⟩,
  ⟨94630,131072,⟨1,2,64⟩,[3]⟩,
  ⟨95846,131072,⟨1,2,-64⟩,[25]⟩,
  ⟨95878,131072,⟨1,2,-64⟩,[7, 31]⟩,
  ⟨98406,131072,⟨1,2,-64⟩,[47]⟩,
  ⟨98438,131072,⟨1,2,64⟩,[13]⟩,
  ⟨98598,131072,⟨1,2,64⟩,[19]⟩,
  ⟨100358,131072,⟨1,2,64⟩,[7]⟩,
  ⟨100614,131072,⟨1,2,64⟩,[37]⟩,
  ⟨100998,131072,⟨1,2,-64⟩,[7, 7]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows20_checked : rows20.all Progression.verify = true := by decide +kernel

def rows21 : List Progression := [
  ⟨101350,131072,⟨1,2,64⟩,[7]⟩,
  ⟨101510,131072,⟨1,2,-64⟩,[9, 3]⟩,
  ⟨102502,131072,⟨1,2,-64⟩,[9]⟩,
  ⟨103910,131072,⟨1,2,64⟩,[17]⟩,
  ⟨104422,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨104550,131072,⟨1,2,64⟩,[59]⟩,
  ⟨105350,131072,⟨1,2,64⟩,[71]⟩,
  ⟨105382,131072,⟨1,2,64⟩,[57]⟩,
  ⟨105446,131072,⟨1,2,64⟩,[43]⟩,
  ⟨105574,131072,⟨1,2,-64⟩,[3]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows21_checked : rows21.all Progression.verify = true := by decide +kernel

def rows22 : List Progression := [
  ⟨105830,131072,⟨1,2,-64⟩,[21, 3]⟩,
  ⟨106246,131072,⟨1,2,-64⟩,[37]⟩,
  ⟨106630,131072,⟨1,2,-64⟩,[7, 55]⟩,
  ⟨106758,131072,⟨1,2,-64⟩,[17]⟩,
  ⟨107014,131072,⟨1,2,64⟩,[3]⟩,
  ⟨107430,131072,⟨1,2,64⟩,[7]⟩,
  ⟨107494,131072,⟨1,2,64⟩,[41]⟩,
  ⟨107782,131072,⟨1,2,-64⟩,[9]⟩,
  ⟨108294,131072,⟨1,2,64⟩,[25]⟩,
  ⟨109222,131072,⟨1,2,64⟩,[31]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows22_checked : rows22.all Progression.verify = true := by decide +kernel

def rows23 : List Progression := [
  ⟨109478,131072,⟨1,2,64⟩,[17]⟩,
  ⟨109574,131072,⟨1,2,64⟩,[21]⟩,
  ⟨110182,131072,⟨1,2,-64⟩,[3]⟩,
  ⟨110598,131072,⟨1,2,64⟩,[31]⟩,
  ⟨111366,131072,⟨1,2,64⟩,[79]⟩,
  ⟨112230,131072,⟨1,2,-64⟩,[19]⟩,
  ⟨112294,131072,⟨1,2,64⟩,[15]⟩,
  ⟨112646,131072,⟨1,2,64⟩,[9]⟩,
  ⟨114534,131072,⟨1,2,64⟩,[11]⟩,
  ⟨114822,131072,⟨1,2,-64⟩,[23, 39]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows23_checked : rows23.all Progression.verify = true := by decide +kernel

def rows24 : List Progression := [
  ⟨114918,131072,⟨1,2,64⟩,[23, 21]⟩,
  ⟨114982,131072,⟨1,2,64⟩,[47]⟩,
  ⟨116006,131072,⟨1,2,64⟩,[9]⟩,
  ⟨116582,131072,⟨1,2,-64⟩,[13]⟩,
  ⟨116742,131072,⟨1,2,64⟩,[5]⟩,
  ⟨116870,131072,⟨1,2,-64⟩,[57, 5]⟩,
  ⟨118438,131072,⟨1,2,64⟩,[15]⟩,
  ⟨119782,131072,⟨1,2,-64⟩,[37]⟩,
  ⟨123910,131072,⟨1,2,64⟩,[37]⟩,
  ⟨124134,131072,⟨1,2,64⟩,[31, 9]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows24_checked : rows24.all Progression.verify = true := by decide +kernel

def rows25 : List Progression := [
  ⟨125158,131072,⟨1,2,64⟩,[3, 7]⟩,
  ⟨125926,131072,⟨1,2,64⟩,[9]⟩,
  ⟨126694,131072,⟨1,2,64⟩,[15]⟩,
  ⟨127622,131072,⟨1,2,-64⟩,[21]⟩,
  ⟨128262,131072,⟨1,2,-64⟩,[13]⟩,
  ⟨128742,131072,⟨1,2,64⟩,[5]⟩,
  ⟨129254,131072,⟨1,2,64⟩,[5]⟩,
  ⟨129766,131072,⟨1,2,64⟩,[3]⟩,
  ⟨130054,131072,⟨1,2,64⟩,[3]⟩,
  ⟨130470,131072,⟨1,2,64⟩,[53]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem rows25_checked : rows25.all Progression.verify = true := by decide +kernel

def allRows : List Progression := ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ (rows16 ++ (rows17 ++ rows18))) ++ ((rows19 ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ rows25)))))

private theorem append_checked {a b : List Progression}
    (ha : a.all Progression.verify = true) (hb : b.all Progression.verify = true) :
    (a ++ b).all Progression.verify = true := by rw [List.all_append, ha, hb]; rfl

set_option maxHeartbeats 2000000 in
private theorem all_checked : allRows.all Progression.verify = true :=
  (append_checked (append_checked (append_checked (append_checked rows0_checked (append_checked rows1_checked rows2_checked)) (append_checked rows3_checked (append_checked rows4_checked rows5_checked))) (append_checked (append_checked rows6_checked (append_checked rows7_checked rows8_checked)) (append_checked (append_checked rows9_checked rows10_checked) (append_checked rows11_checked rows12_checked)))) (append_checked (append_checked (append_checked rows13_checked (append_checked rows14_checked rows15_checked)) (append_checked rows16_checked (append_checked rows17_checked rows18_checked))) (append_checked (append_checked rows19_checked (append_checked rows20_checked rows21_checked)) (append_checked (append_checked rows22_checked rows23_checked) (append_checked rows24_checked rows25_checked)))))

theorem covered {n : ℕ} (hn : 71 ≤ n)
    (h : ∃ w ∈ allRows, n % w.modulus = w.residue) : Has n := by
  obtain ⟨w, hw, hr⟩ := h
  exact w.correct ((List.all_eq_true.mp all_checked) _ hw) hn hr

#print axioms covered
end A336344EvenCover
