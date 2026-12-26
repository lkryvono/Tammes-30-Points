import Tammes.LocCase
import N30.LocK
import N30.Main

/-! # 30 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `1699 / 500000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest30`. -/

namespace N30
open Tammes

theorem local_unique (c : ℝ) (X : Fin 30 → V) (H : IsX c X) : SUnique c X edges faces prod (1699 / 500000) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N30
#print axioms N30.local_unique
