module

public import RomanoffUpperBound.ZDP2
public import RomanoffUpperBound.BaseProfOth
import RomanoffUpperBound.ShardC1_1


namespace RomanoffUpperBound

@[expose] public def SUM_oth_1 : ℕ := 560619591897725895942639170360292204293387270935097956341679230560

public theorem dot_oth_1_eq : dotEval256 p43_oth_1 p5_oth U2Tab = SUM_oth_1 := by
  decide +kernel

end RomanoffUpperBound
