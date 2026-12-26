import N30.Star.Rows
import N30.Star.OppH
import N30.Opp
import Tammes.StarPrice4
import N30.Star.C00
import N30.Star.C01
import N30.Star.C02
import N30.Star.C03
import N30.Star.C04
import N30.Star.C05
import N30.Star.C06
import N30.Star.C07
import N30.Star.C10
import N30.Star.C11
import N30.Star.C12
import N30.Star.C13
import N30.Star.C14
import N30.Star.C15
import N30.Star.C16
import N30.Star.C17
import N30.Star.C20
import N30.Star.C21
import N30.Star.C22
import N30.Star.C23
import N30.Star.C24
import N30.Star.C25
import N30.Star.C26
import N30.Star.C31
import N30.Star.C32
import N30.Star.C33
import N30.Star.C34
import N30.Star.C35
import N30.Star.C36
import N30.Star.C37
import N30.Star.C42
import N30.Star.C43
import N30.Star.C44
import N30.Star.C45
import N30.Star.C46
import N30.Star.C47
import N30.Star.C54
import N30.Star.C55
import N30.Star.C56
import N30.Star.C57
import N30.Star.C58
import N30.Star.C66
import N30.Star.C67
import N30.Star.C68
import N30.Star.C69
import N30.Star.C70
import N30.Star.C79
import N30.Star.C80

/-! # The prices of the stars for 30 points (written by work/face/star/genglue.py)

For each class of numbers of degrees that is searched, `N30.Star.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N30/Star/T<i>.lean are prices of stars (`StarsP`) for every hull.
`X1`: prices with parts of neighbouring stars (data of X4), `X2`, `X3`: shares of the tiles (data of X1). `none`: the prices exclude the other classes. -/

set_option maxRecDepth 100000
noncomputable section
namespace N30
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK

theorem geo (Y : Fin 30 → V) (T : Atlas 30) (R g : Fin 30 → Fin 30 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

namespace Star
theorem prices2 (T : Atlas 30) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 30) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (OppH.prices H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C00.X1 [0, 12, 18, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C00.X2 [0, 12, 18, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C00.X3 [0, 12, 18, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C01.X1 [0, 13, 16, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C01.X2 [0, 13, 16, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C01.X3 [0, 13, 16, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C02.X1 [0, 14, 14, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C02.X2 [0, 14, 14, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C02.X3 [0, 14, 14, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C03.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C03.X1 [0, 15, 12, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C03.fin C03.words
theorem C03.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C03.X2 [0, 15, 12, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C03.sy2 C03.fc2 C03.sc2 (by decide +kernel)
theorem C03.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C03.X3 [0, 15, 12, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C03.sy3 C03.fc3 C03.sc3 (by decide +kernel)
theorem C04.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C04.X1 [0, 16, 10, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C04.fin C04.words
theorem C04.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C04.X2 [0, 16, 10, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C04.sy2 C04.fc2 C04.sc2 (by decide +kernel)
theorem C04.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C04.X3 [0, 16, 10, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C04.sy3 C04.fc3 C04.sc3 (by decide +kernel)
theorem C05.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C05.X1 [0, 17, 8, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C05.fin C05.words
theorem C05.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C05.X2 [0, 17, 8, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C05.sy2 C05.fc2 C05.sc2 (by decide +kernel)
theorem C05.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C05.X3 [0, 17, 8, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C05.sy3 C05.fc3 C05.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C10.X1 [1, 10, 19, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C10.X2 [1, 10, 19, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C10.X3 [1, 10, 19, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C11.X1 [1, 11, 17, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C11.X2 [1, 11, 17, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C11.X3 [1, 11, 17, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C12.X1 [1, 12, 15, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C12.X2 [1, 12, 15, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C12.X3 [1, 12, 15, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)
theorem C13.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C13.X1 [1, 13, 13, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C13.fin C13.words
theorem C13.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C13.X2 [1, 13, 13, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C13.sy2 C13.fc2 C13.sc2 (by decide +kernel)
theorem C13.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C13.X3 [1, 13, 13, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C13.sy3 C13.fc3 C13.sc3 (by decide +kernel)
theorem C14.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C14.X1 [1, 14, 11, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C14.fin C14.words
theorem C14.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C14.X2 [1, 14, 11, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C14.sy2 C14.fc2 C14.sc2 (by decide +kernel)
theorem C14.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C14.X3 [1, 14, 11, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C14.sy3 C14.fc3 C14.sc3 (by decide +kernel)
theorem C15.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C15.X1 [1, 15, 9, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C15.fin C15.words
theorem C15.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C15.X2 [1, 15, 9, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C15.sy2 C15.fc2 C15.sc2 (by decide +kernel)
theorem C15.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C15.X3 [1, 15, 9, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C15.sy3 C15.fc3 C15.sc3 (by decide +kernel)
theorem C20.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C20.X1 [2, 8, 20, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C20.fin C20.words
theorem C20.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C20.X2 [2, 8, 20, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C20.sy2 C20.fc2 C20.sc2 (by decide +kernel)
theorem C20.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C20.X3 [2, 8, 20, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C20.sy3 C20.fc3 C20.sc3 (by decide +kernel)
theorem C21.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C21.X1 [2, 9, 18, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C21.fin C21.words
theorem C21.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C21.X2 [2, 9, 18, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C21.sy2 C21.fc2 C21.sc2 (by decide +kernel)
theorem C21.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C21.X3 [2, 9, 18, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C21.sy3 C21.fc3 C21.sc3 (by decide +kernel)
theorem C22.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C22.X1 [2, 10, 16, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C22.fin C22.words
theorem C22.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C22.X2 [2, 10, 16, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C22.sy2 C22.fc2 C22.sc2 (by decide +kernel)
theorem C22.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C22.X3 [2, 10, 16, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C22.sy3 C22.fc3 C22.sc3 (by decide +kernel)
theorem C23.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C23.X1 [2, 11, 14, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C23.fin C23.words
theorem C23.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C23.X2 [2, 11, 14, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C23.sy2 C23.fc2 C23.sc2 (by decide +kernel)
theorem C23.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C23.X3 [2, 11, 14, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C23.sy3 C23.fc3 C23.sc3 (by decide +kernel)
theorem C24.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C24.X1 [2, 12, 12, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C24.fin C24.words
theorem C24.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C24.X2 [2, 12, 12, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C24.sy2 C24.fc2 C24.sc2 (by decide +kernel)
theorem C24.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C24.X3 [2, 12, 12, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C24.sy3 C24.fc3 C24.sc3 (by decide +kernel)
theorem C25.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C25.X1 [2, 13, 10, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C25.fin C25.words
theorem C25.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C25.X2 [2, 13, 10, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C25.sy2 C25.fc2 C25.sc2 (by decide +kernel)
theorem C25.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C25.X3 [2, 13, 10, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C25.sy3 C25.fc3 C25.sc3 (by decide +kernel)
theorem C31.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C31.X1 [3, 6, 21, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C31.fin C31.words
theorem C31.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C31.X2 [3, 6, 21, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C31.sy2 C31.fc2 C31.sc2 (by decide +kernel)
theorem C31.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C31.X3 [3, 6, 21, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C31.sy3 C31.fc3 C31.sc3 (by decide +kernel)
theorem C32.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C32.X1 [3, 7, 19, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C32.fin C32.words
theorem C32.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C32.X2 [3, 7, 19, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C32.sy2 C32.fc2 C32.sc2 (by decide +kernel)
theorem C32.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C32.X3 [3, 7, 19, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C32.sy3 C32.fc3 C32.sc3 (by decide +kernel)
theorem C33.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C33.X1 [3, 8, 17, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C33.fin C33.words
theorem C33.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C33.X2 [3, 8, 17, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C33.sy2 C33.fc2 C33.sc2 (by decide +kernel)
theorem C33.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C33.X3 [3, 8, 17, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C33.sy3 C33.fc3 C33.sc3 (by decide +kernel)
theorem C34.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C34.X1 [3, 9, 15, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C34.fin C34.words
theorem C34.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C34.X2 [3, 9, 15, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C34.sy2 C34.fc2 C34.sc2 (by decide +kernel)
theorem C34.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C34.X3 [3, 9, 15, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C34.sy3 C34.fc3 C34.sc3 (by decide +kernel)
theorem C35.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C35.X1 [3, 10, 13, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C35.fin C35.words
theorem C35.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C35.X2 [3, 10, 13, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C35.sy2 C35.fc2 C35.sc2 (by decide +kernel)
theorem C35.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C35.X3 [3, 10, 13, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C35.sy3 C35.fc3 C35.sc3 (by decide +kernel)
theorem C36.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C36.X1 [3, 11, 11, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C36.fin C36.words
theorem C36.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C36.X2 [3, 11, 11, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C36.sy2 C36.fc2 C36.sc2 (by decide +kernel)
theorem C36.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C36.X3 [3, 11, 11, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C36.sy3 C36.fc3 C36.sc3 (by decide +kernel)
theorem C43.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C43.X1 [4, 5, 20, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C43.fin C43.words
theorem C43.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C43.X2 [4, 5, 20, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C43.sy2 C43.fc2 C43.sc2 (by decide +kernel)
theorem C43.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C43.X3 [4, 5, 20, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C43.sy3 C43.fc3 C43.sc3 (by decide +kernel)
theorem C44.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C44.X1 [4, 6, 18, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C44.fin C44.words
theorem C44.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C44.X2 [4, 6, 18, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C44.sy2 C44.fc2 C44.sc2 (by decide +kernel)
theorem C44.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C44.X3 [4, 6, 18, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C44.sy3 C44.fc3 C44.sc3 (by decide +kernel)
theorem C45.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C45.X1 [4, 7, 16, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C45.fin C45.words
theorem C45.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C45.X2 [4, 7, 16, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C45.sy2 C45.fc2 C45.sc2 (by decide +kernel)
theorem C45.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C45.X3 [4, 7, 16, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C45.sy3 C45.fc3 C45.sc3 (by decide +kernel)
theorem C46.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C46.X1 [4, 8, 14, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C46.fin C46.words
theorem C46.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C46.X2 [4, 8, 14, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C46.sy2 C46.fc2 C46.sc2 (by decide +kernel)
theorem C46.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C46.X3 [4, 8, 14, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C46.sy3 C46.fc3 C46.sc3 (by decide +kernel)
theorem C57.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C57.X1 [5, 5, 17, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C57.fin C57.words
theorem C57.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C57.X2 [5, 5, 17, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C57.sy2 C57.fc2 C57.sc2 (by decide +kernel)
theorem C57.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C57.X3 [5, 5, 17, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C57.sy3 C57.fc3 C57.sc3 (by decide +kernel)
end Star

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 18, 0], [0, 13, 16, 1], [0, 14, 14, 2], [0, 15, 12, 3], [0, 16, 10, 4], [0, 17, 8, 5], [1, 10, 19, 0], [1, 11, 17, 1], [1, 12, 15, 2], [1, 13, 13, 3], [1, 14, 11, 4], [1, 15, 9, 5], [2, 8, 20, 0], [2, 9, 18, 1], [2, 10, 16, 2], [2, 11, 14, 3], [2, 12, 12, 4], [2, 13, 10, 5], [3, 6, 21, 0], [3, 7, 19, 1], [3, 8, 17, 2], [3, 9, 15, 3], [3, 10, 13, 4], [3, 11, 11, 5], [4, 5, 20, 1], [4, 6, 18, 2], [4, 7, 16, 3], [4, 8, 14, 4], [5, 5, 17, 3]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 18, 6, 6], [0, 19, 4, 7], [0, 20, 2, 8], [0, 21, 0, 9], [1, 16, 7, 6], [1, 17, 5, 7], [1, 18, 3, 8], [1, 19, 1, 9], [2, 14, 8, 6], [2, 15, 6, 7], [2, 16, 4, 8], [2, 17, 2, 9], [2, 18, 0, 10], [3, 12, 9, 6], [3, 13, 7, 7], [3, 14, 5, 8], [3, 15, 3, 9], [3, 16, 1, 10], [4, 4, 22, 0], [4, 9, 12, 5], [4, 10, 10, 6], [4, 11, 8, 7], [4, 12, 6, 8], [4, 13, 4, 9], [4, 14, 2, 10], [4, 15, 0, 11], [5, 2, 23, 0], [5, 3, 21, 1], [5, 4, 19, 2], [5, 6, 15, 4], [5, 7, 13, 5], [5, 8, 11, 6], [5, 9, 9, 7], [5, 10, 7, 8], [5, 11, 5, 9], [5, 12, 3, 10], [5, 13, 1, 11], [6, 0, 24, 0], [6, 1, 22, 1], [6, 2, 20, 2], [6, 3, 18, 3], [6, 4, 16, 4], [6, 5, 14, 5], [6, 6, 12, 6], [6, 7, 10, 7], [6, 8, 8, 8], [6, 9, 6, 9], [6, 10, 4, 10], [6, 11, 2, 11], [6, 12, 0, 12], [7, 0, 21, 2], [7, 1, 19, 3], [7, 2, 17, 4], [7, 3, 15, 5], [7, 4, 13, 6], [7, 5, 11, 7], [7, 6, 9, 8], [7, 7, 7, 9], [7, 8, 5, 10], [7, 9, 3, 11], [7, 10, 1, 12], [8, 0, 18, 4], [8, 1, 16, 5], [8, 2, 14, 6], [8, 3, 12, 7], [8, 4, 10, 8], [8, 5, 8, 9], [8, 6, 6, 10], [8, 7, 4, 11], [8, 8, 2, 12], [8, 9, 0, 13], [9, 0, 15, 6], [9, 1, 13, 7], [9, 2, 11, 8], [9, 3, 9, 9], [9, 4, 7, 10], [9, 5, 5, 11], [9, 6, 3, 12], [9, 7, 1, 13], [10, 0, 12, 8], [10, 1, 10, 9], [10, 2, 8, 10], [10, 3, 6, 11], [10, 4, 4, 12], [10, 5, 2, 13], [10, 6, 0, 14], [11, 0, 9, 10], [11, 1, 7, 11], [11, 2, 5, 12], [11, 3, 3, 13], [11, 4, 1, 14], [12, 0, 6, 12], [12, 1, 4, 13], [12, 2, 2, 14], [12, 3, 0, 15], [13, 0, 3, 14], [13, 1, 1, 15], [14, 0, 0, 16]]

theorem classes_all : ∀ a b c d, a + b + c + d = 30 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 14 := by omega
  have hd : d ≤ 16 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 30 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 30, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C06.fin rfl Star.C06.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C07.fin rfl Star.C07.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 314765318) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 35433464) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C16.fin rfl Star.C16.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C17.fin rfl Star.C17.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 148504152) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C26.fin rfl Star.C26.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 261574839) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C37.fin rfl Star.C37.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 95313673) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C42.fin rfl Star.C42.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C47.fin rfl Star.C47.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 208384361) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C54.fin rfl Star.C54.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C55.fin rfl Star.C55.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C56.fin rfl Star.C56.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C58.fin rfl Star.C58.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 321455049) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 42123195) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C66.fin rfl Star.C66.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C67.fin rfl Star.C67.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C68.fin rfl Star.C68.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C69.fin rfl Star.C69.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C70.fin rfl Star.C70.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 155193882) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C79.fin rfl Star.C79.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C80.fin rfl Star.C80.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 268264570) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 102003404) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G

end N30
end
