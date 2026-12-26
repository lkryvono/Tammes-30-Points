import N30.LocData

/-! # The three kernel checks of the local certificate for 30 points -/

namespace N30
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := by decide +kernel
theorem loc2 : LocData.inst.ok2 = true := by decide +kernel
theorem loc3 : LocData.inst.ok3 = true := by decide +kernel
end N30
