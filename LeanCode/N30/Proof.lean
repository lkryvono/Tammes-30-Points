import N30.Final
import N30.B.All
import N30.B.Search8

/-! # 30 points: the theorem

`tammes30_searches` (N30/Final.lean) contains everything except the two searches; `search` (N30/B/All.lean) and `search8` (N30/B/Search8.lean) are these. -/

namespace N30

/-- **Tammes' problem for 30 points** -/
theorem tammes30 : Tammes30 := tammes30_searches search search8

end N30
#print axioms N30.tammes30
