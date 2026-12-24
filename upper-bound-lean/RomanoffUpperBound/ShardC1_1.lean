module

public import RomanoffUpperBound.ZDP1
public import RomanoffUpperBound.BaseProfC1
import RomanoffUpperBound.ShardOth_3


namespace RomanoffUpperBound

@[expose] public def SUM_048_b : ℕ := 13785110530461056035489897543035123126292547290872344655624401692800

public theorem dot_048_b_eq : dotEval256 p43_048_b p5_048 U1Tab = SUM_048_b := by decide +kernel

end RomanoffUpperBound
