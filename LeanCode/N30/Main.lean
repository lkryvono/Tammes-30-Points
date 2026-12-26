import Tammes.MainCases
import Tammes.GeoMain
import N30.Ref
import N30.Base

/-! # 30 points: the main theorem from the open statements

`Rest30`: what has to be proved. The existence of the reference is in N30/Ref.lean. -/

namespace N30
open Tammes Hull27
open scoped RealInnerProductSpace

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest30 (left : List (List (Triple 30))) (del : ℝ) : Prop where
  /-- no 31 points -/
  none : SNone 31 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 781551875095077 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 30 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest30.tammes30 {left : List (List (Triple 30))} {del : ℝ} (H : Rest30 left del) : Tammes30 := by
  refine tammes30_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 781551875095077 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := fun Y => Congruent Y X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n) fun _ _ h => h.of_comp
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N30
#print axioms N30.Rest30.tammes30
