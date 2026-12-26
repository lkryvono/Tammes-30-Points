import N30.Ends
import N30.KB0

/-! # 30 points: the neighbourhood of the reference (worker D, written by work/d/next/last.py)

The tree of boxes `into0` (worker F, from worker X5's tree) ends in boxes of N30/Ends.lean. -/

namespace N30
open Tammes Tammes.CertK

theorem faces0 : triples 30 K0.F = faces := by decide +kernel
theorem near : ∀ c : ℝ, c ≤ 781551875095077 / 10 ^ 15 → SNear c0 c edges faces prod (1699 / 500000) :=
  near_of K0.root (faces0 ▸ into0) (by decide +kernel)

end N30
#print axioms N30.near
