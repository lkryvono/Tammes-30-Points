import Tammes.BigCuts
import N30.CG16
import N30.CG32
import N30.Star.Rows
import N30.Star.Bud

/-! # The cuts of the search of 30 are sound (worker E)

`N30.K`: the test of a cut in the kernel with the tables of 30: PACK with the lower bounds `Star.VF` and the budget 5901790474 of the first cost, ANGLE with the grids of 16 and 32 parts.
It never applies to a part of the triangulation of a hull or of its mirror image. -/

noncomputable section
namespace N30
open Tammes Tammes.Big.C Hull27.Atlas

abbrev K : List ℕ → ℕ → Bool := cutK Star.VF 30 5901790474 CG16.G CG32.G

theorem nocuts {T : Hull27.Atlas 30} (I : Tammes.Star.Geo c0 T) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    Tammes.Big.W.NoCut K T ∧ Tammes.Big.W.NoCut K (Tammes.Wide.flip T) :=
  Tammes.Big.C.nocuts (by unfold c0; norm_num) (by unfold c0; norm_num) Star.rowsF Star.budF CG16.ok CG32.ok I reg
end N30
end
