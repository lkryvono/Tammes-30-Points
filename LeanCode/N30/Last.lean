import N30.Main
import N30.Loc
import N30.Near
import N30.COut
import N30.CE

/-! # 30 points: what is open after the certificates (worker D)

The certificates exclude the triangulations of `left` and `left8`, the triangulation of the reference leads to its neighbourhood, and there the reference is the only configuration. Open are only
"no 31 points" and the search. -/

namespace N30
open Tammes

theorem rest30 (none : SNone 31 c0) (search : SSearch c0 ((faces :: left) ++ left8)) : Rest30 (left ++ left8) (1699 / 500000) where
  none := none
  search := search
  out l h := (List.mem_append.mp h).elim (out l) (outE l)
  near := near
  unique := local_unique

theorem tammes30_open (none : SNone 31 c0) (search : SSearch c0 ((faces :: left) ++ left8)) : Tammes30 := (rest30 none search).tammes30

end N30
#print axioms N30.tammes30_open
