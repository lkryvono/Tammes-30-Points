import N30.Last
import N30.More
import N30.Search

/-! # 30 points: the theorem from the two searches (worker D)

"No 31 points", the degrees and "every 3-cycle is a tile" are in N30/More, Pair, Degrees and Clique, everything behind the search in N30/Last.lean. -/

namespace N30
open Tammes

theorem tammes30_searches (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) : Tammes30 :=
  tammes30_open none31 (both_searches search search8)

end N30
#print axioms N30.tammes30_searches
