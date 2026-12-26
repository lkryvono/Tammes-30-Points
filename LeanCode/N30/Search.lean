import Tammes.MainDeg
import N30.Degrees

/-! # 30 points: the whole search from its two parts (as N22/Search.lean of worker E) -/

namespace N30
open Tammes Hull27

/-- **The whole search** from the search for the degrees 4 to 7 and the search from a vertex of degree 8 (part C) -/
theorem both_searches {L L8 : List (List (Triple 30))} (a : SSearchD c0 4 7 L) (b : SSearch8 c0 L8) : SSearch c0 (L ++ L8) :=
  a.with8 b (fun H s => degrees H s) fun H s => clique H s

end N30
#print axioms N30.both_searches
