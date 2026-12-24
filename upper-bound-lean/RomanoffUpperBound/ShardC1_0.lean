module

public import RomanoffUpperBound.ZDP1
public import RomanoffUpperBound.BaseProfC1


namespace RomanoffUpperBound

@[expose] public def SUM_0 : ℕ := 10761436247542711852285476874399668461317102028671770693701271552000
@[expose] public def SUM_04 : ℕ := 17306564325557947473264727102147942937180178826476582257296435224000
@[expose] public def SUM_048_a : ℕ := 4753892380497237545276109528351821972002114597716644157594099988800

public theorem dot_0_eq : dotEval256 p43_0 p5_0 U1Tab = SUM_0 := by decide +kernel
public theorem dot_04_eq : dotEval256 p43_04 p5_04 U1Tab = SUM_04 := by decide +kernel
public theorem dot_048_a_eq : dotEval256 p43_048_a p5_048 U1Tab = SUM_048_a := by decide +kernel

end RomanoffUpperBound
