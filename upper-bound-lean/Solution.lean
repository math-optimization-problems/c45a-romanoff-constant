module

public import RomanoffUpperBound.Defs

import RomanoffUpperBound.Main


public section

theorem solution : RomanoffC45aUB.romanoffUpperDensity < (4894 : ℝ) / 10000 :=
  RomanoffUpperBound.romanoff_ub_4894

end
