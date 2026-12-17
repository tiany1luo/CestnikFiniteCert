import F37GeomBase
import F37GeomB0_1
import F37GeomSec0_1_513
import F37GeomSec1_513_1025
import F37GeomSec2_1025_1537
import F37GeomSec3_1537_2049
import F37GeomSec4_2049_2657
import F37GeomB2657_2785
import F37GeomB2785_2913
import F37GeomB2913_3041
import F37GeomB3041_3169
import F37GeomB3169_3297
namespace F37GeomPartial
open F37GeomBase Mr002FormalF1.FiniteChecker Mr002TrillionShards
set_option maxRecDepth 8192
theorem verified : checkAllBlocks S target first lastLe master 0 3297 = .ok () :=
  (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB0_1.verified (checkAllBlocks_append F37GeomSec0_1_513.verified F37GeomSec1_513_1025.verified)) (checkAllBlocks_append F37GeomSec2_1025_1537.verified (checkAllBlocks_append F37GeomSec3_1537_2049.verified F37GeomSec4_2049_2657.verified))) (checkAllBlocks_append (checkAllBlocks_append F37GeomB2657_2689.verified (checkAllBlocks_append F37GeomB2689_2721.verified F37GeomB2721_2753.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB2753_2785.verified F37GeomB2785_2817.verified) (checkAllBlocks_append F37GeomB2817_2849.verified F37GeomB2849_2881.verified)))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB2881_2913.verified (checkAllBlocks_append F37GeomB2913_2945.verified F37GeomB2945_2977.verified)) (checkAllBlocks_append F37GeomB2977_3009.verified (checkAllBlocks_append F37GeomB3009_3041.verified F37GeomB3041_3073.verified))) (checkAllBlocks_append (checkAllBlocks_append F37GeomB3073_3105.verified (checkAllBlocks_append F37GeomB3105_3137.verified F37GeomB3137_3169.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB3169_3201.verified F37GeomB3201_3233.verified) (checkAllBlocks_append F37GeomB3233_3265.verified F37GeomB3265_3297.verified)))))
#print axioms verified
end F37GeomPartial
