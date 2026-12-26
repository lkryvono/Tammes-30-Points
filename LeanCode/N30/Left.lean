import Tammes.GenBlocks
import N30.Maps
import N30.Base

/-! # The 30180 triangulations with 30 vertices that the search leaves, and 1030 with a vertex of degree 8 (worker F, written by work/F/n30/gen30.py)

Number 0 is the triangulation `N30.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N30
open Tammes Tammes.Gen

/-- the triangulations 1 to 30179 -/
def left : List (List (Triple 30)) := mapsB 30 HB 1 (nH - 1)
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 30)) := mapsB 30 HB8 0 nH8
theorem map0 : mapOf 30 (hullB 30 HB 0) = faces := by decide +kernel
theorem all_maps : mapsB 30 HB 0 nH = faces :: left := mapsB_cons map0

end N30
end
