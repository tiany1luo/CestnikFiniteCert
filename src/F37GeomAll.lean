import F37GeomBase
import F37GeomPartial
import F37GeomB3297_3425
import F37GeomB3425_3553
import F37GeomB3553_3681
import F37GeomB3681_3809
import F37GeomB3809_3937
import F37GeomB3937_4065
import F37GeomB4065_4193
import F37GeomB4193_4321
import F37GeomB4321_4449
import F37GeomB4449_4577
import F37GeomB4577_4705
import F37GeomB4705_4833
import F37GeomB4833_4961
import F37GeomB4961_5089
import F37GeomB5089_5217
import F37GeomB5217_5345
import F37GeomB5345_5473
import F37GeomB5473_5475

namespace F37GeomAll
open F37GeomBase Mr002FormalF1.FiniteChecker Mr002TrillionShards
set_option autoImplicit false
set_option maxRecDepth 32768
theorem allBlocks : checkAllBlocks S target first lastLe master 0 5475 = .ok () :=
  (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomPartial.verified F37GeomB3297_3329.verified) (checkAllBlocks_append F37GeomB3329_3361.verified F37GeomB3361_3393.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB3393_3425.verified F37GeomB3425_3457.verified) (checkAllBlocks_append F37GeomB3457_3489.verified F37GeomB3489_3521.verified))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB3521_3553.verified F37GeomB3553_3585.verified) (checkAllBlocks_append F37GeomB3585_3617.verified F37GeomB3617_3649.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB3649_3681.verified F37GeomB3681_3713.verified) (checkAllBlocks_append F37GeomB3713_3745.verified (checkAllBlocks_append F37GeomB3745_3777.verified F37GeomB3777_3809.verified))))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB3809_3841.verified F37GeomB3841_3873.verified) (checkAllBlocks_append F37GeomB3873_3905.verified F37GeomB3905_3937.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB3937_3969.verified F37GeomB3969_4001.verified) (checkAllBlocks_append F37GeomB4001_4033.verified (checkAllBlocks_append F37GeomB4033_4065.verified F37GeomB4065_4097.verified)))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB4097_4129.verified F37GeomB4129_4161.verified) (checkAllBlocks_append F37GeomB4161_4193.verified F37GeomB4193_4225.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB4225_4257.verified F37GeomB4257_4289.verified) (checkAllBlocks_append F37GeomB4289_4321.verified (checkAllBlocks_append F37GeomB4321_4353.verified F37GeomB4353_4385.verified)))))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB4385_4417.verified F37GeomB4417_4449.verified) (checkAllBlocks_append F37GeomB4449_4481.verified F37GeomB4481_4513.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB4513_4545.verified F37GeomB4545_4577.verified) (checkAllBlocks_append F37GeomB4577_4609.verified F37GeomB4609_4641.verified))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB4641_4673.verified F37GeomB4673_4705.verified) (checkAllBlocks_append F37GeomB4705_4737.verified F37GeomB4737_4769.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB4769_4801.verified F37GeomB4801_4833.verified) (checkAllBlocks_append F37GeomB4833_4865.verified (checkAllBlocks_append F37GeomB4865_4897.verified F37GeomB4897_4929.verified))))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB4929_4961.verified F37GeomB4961_4993.verified) (checkAllBlocks_append F37GeomB4993_5025.verified F37GeomB5025_5057.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB5057_5089.verified F37GeomB5089_5121.verified) (checkAllBlocks_append F37GeomB5121_5153.verified (checkAllBlocks_append F37GeomB5153_5185.verified F37GeomB5185_5217.verified)))) (checkAllBlocks_append (checkAllBlocks_append (checkAllBlocks_append F37GeomB5217_5249.verified F37GeomB5249_5281.verified) (checkAllBlocks_append F37GeomB5281_5313.verified F37GeomB5313_5345.verified)) (checkAllBlocks_append (checkAllBlocks_append F37GeomB5345_5377.verified F37GeomB5377_5409.verified) (checkAllBlocks_append F37GeomB5409_5441.verified (checkAllBlocks_append F37GeomB5441_5473.verified F37GeomB5473_5475.verified)))))))
theorem pointwise : ∀ j < master.size, checkSingleBlock S target first lastLe master j = .ok () := by
  intro j hj
  rw [F37GeomMaster.masterSize] at hj
  exact checkAllBlocks_sound S target first lastLe master 0 5475 allBlocks j (Nat.zero_le _) hj
#print axioms allBlocks
#print axioms pointwise
end F37GeomAll
