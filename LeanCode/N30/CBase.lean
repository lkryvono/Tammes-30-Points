import Tammes.GenBlocks
import Tammes.MainGrid
import N30.Base
import N30.CT16
import N30.PT32

/-! # The two tables of the single certificates (worker F, written by work/F/n30/gen30.py) -/

namespace N30
open Tammes Tammes.CertK
theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)
end N30
