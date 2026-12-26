import Tammes.DegPair
import N30.More

/-! # 30 points: at most one vertex of degree 8

Written by work/E/mkpair.py from the integers of worker X4 (work/d/next/stage/cert/work/x4/n30/marks88.json). -/

namespace N30
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- two vertices of degree 8 (label 0), other vertices of degree at most 5 (label 1) or at least 6 (label 2) -/
def pair : TagData := .of [-400, -302, -323] [-27867365, -22094659, -23637118] [[51, 0, 49], [0, 0, 0], [0, 0, 0]] [[22, 18, 0], [0, 0, 6], [0, 0, 20]] 0 0

theorem pair_ok : rowsOK (tbOf 33 T32.rows) pair.rows2 = true := by decide +kernel
theorem pair_holds : ∀ r ∈ pair.rows2, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) pair_ok

variable {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ}

theorem one_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a b : Fin 30} (ha : (T.nbr a).card = 8) (hb : (T.nbr b).card = 8) : a = b :=
  no_pair pair (TagData.of_sym ..) c0_lt_one pair_holds (lam := 22702141) (m := 8819422) (by decide +kernel) H s (le_eight H s) ha hb

end N30
