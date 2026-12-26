import Tammes.DegSat
import N30.T32
import N30.Base

/-! # 30 points: no 31 points, all degrees between 4 and 8

Written by work/E/mkcase2.py from the integers of worker X4 (work/d/next/stage/cert/work/x4/n30/pre.json). -/

namespace N30
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- weights for "no 31 points" -/
def sat : SatQ := ⟨-120, -128, 9, 0, -8781507, -9365669, 8992283, 3486829⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-76, -123, -120, -128] [-4111740, -9012367, -8772234, -9361289] [[0, 0], [0, 18, 2, 6], [0, 0, 0, 4], [0, 0, 0, 9]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-11) (564285)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-256, -195, -191, -203] [-18006271, -14270047, -13974448, -14847264] [[0, 23], [0, 5, 3, 9], [0, 0, 0, 7], [0, 0, 0, 14]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -109747), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36573),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -2533018)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ geoRows))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ geoRows)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

/-- **`T(31) < d₀`** -/
theorem none31 : ∀ X : Fin 31 → V, ¬ Sep c0 X :=
  sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)

variable {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 30) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 9012367) (mU := 3425892) (m := 3460549)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 30) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 14270047) (mU := 5324180) (m := 5493283) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

end N30
