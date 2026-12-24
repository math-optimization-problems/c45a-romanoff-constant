module

public import RomanoffUpperBound.ZDP2
public import RomanoffUpperBound.BaseProfOth


namespace RomanoffUpperBound

@[expose] public def SUM_oth_3 : ℕ := 10747725271519344181249517680224741695963117495473215132407287882720

public theorem dot_oth_3_eq : dotEval256 p43_oth_3 p5_oth U2Tab = SUM_oth_3 := by
  decide +kernel

end RomanoffUpperBound
