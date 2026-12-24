module

public import RomanoffUpperBound.ZDP2
public import RomanoffUpperBound.BaseProfOth
import RomanoffUpperBound.ShardOth_0


namespace RomanoffUpperBound

@[expose] public def SUM_oth_2 : ℕ := 3305247200343471052099251068272861073344978846859081207208033127520

public theorem dot_oth_2_eq : dotEval256 p43_oth_2 p5_oth U2Tab = SUM_oth_2 := by
  decide +kernel

end RomanoffUpperBound
