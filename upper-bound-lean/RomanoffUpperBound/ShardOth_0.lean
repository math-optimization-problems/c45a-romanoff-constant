module

public import RomanoffUpperBound.ZDP2
public import RomanoffUpperBound.BaseProfOth
import RomanoffUpperBound.ShardC1_0


namespace RomanoffUpperBound

@[expose] public def SUM_oth_0 : ℕ := 4163426152069486871446588258183465106460516637451153254082925508480

public theorem dot_oth_0_eq : dotEval256 p43_oth_0 p5_oth U2Tab = SUM_oth_0 := by
  decide +kernel

end RomanoffUpperBound
