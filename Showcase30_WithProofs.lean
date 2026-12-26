import Mathlib
import Tammes.LeastDistance
import N30.Proof

/-!
# The Tammes problem for 30 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 30`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`38.5971159538…°` (`tammes_30_points`).

The definitions and the statement are the same as in `Showcase30.lean`. The proof uses the theorem
`N30.tammes30` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes30

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirty points on the unit sphere. The points have the labels `0, …, 29`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 30 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 30 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 30 → Point) (i j : Fin 30) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 30)` is the type of the permutations of the
labels `0, …, 29`. -/
def Congruent (Y Z : Fin 30 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 30)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 30 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Thirty points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₉]` is the family with the entries
`x₀, …, x₂₉`. -/
def X₀ : Fin 30 → Point :=
  ![!₂[ 0.267105084898,  0.234911862436,  0.934596859886],
    !₂[-0.568038415764, -0.603027875882,  0.560080118488],
    !₂[-0.076595376289, -0.820993341777, -0.565776529284],
    !₂[-0.406432926953, -0.913680471100, -0.000522129885],
    !₂[ 0.356201354863, -0.412908527786,  0.838228574122],
    !₂[ 0.185064605130,  0.789747709945,  0.584850106065],
    !₂[ 0.743510103949,  0.606018295106,  0.282726990793],
    !₂[-0.404319692049,  0.865593782861,  0.295420022499],
    !₂[ 0.386057915723, -0.423061910720, -0.819742584843],
    !₂[-0.546181757857,  0.764578535757, -0.342206297493],
    !₂[ 0.367283595203, -0.925993382381, -0.087401467276],
    !₂[-0.250298270617, -0.176045736270,  0.952028715149],
    !₂[-0.786299781030,  0.018222803216,  0.617576378916],
    !₂[-0.253930845256, -0.293049814302, -0.921759693285],
    !₂[ 0.036852164544,  0.756041317732, -0.653485611050],
    !₂[-0.898042517808,  0.075933626455, -0.433305574142],
    !₂[ 0.637184440392,  0.678472518810, -0.365610489650],
    !₂[ 0.192521453007,  0.192688918772, -0.962188375899],
    !₂[-0.341455337754,  0.464556680083,  0.817065078993],
    !₂[ 0.149084599971,  0.987812196414, -0.044730824586],
    !₂[ 0.040531415207, -0.873695259278,  0.484782217389],
    !₂[-0.439937487048,  0.335006943380, -0.833201869523],
    !₂[-0.676056081736, -0.554380879178, -0.485396760547],
    !₂[ 0.814385132930, -0.484100791471, -0.320036371307],
    !₂[ 0.761566684373,  0.090924413021, -0.641676660297],
    !₂[-0.937975359822, -0.337052431116,  0.081227354047],
    !₂[-0.890467036942,  0.439264201287,  0.118808322886],
    !₂[ 0.744849654327, -0.579753377229,  0.330280205341],
    !₂[ 0.996655790334,  0.078095547274, -0.024048307424],
    !₂[ 0.797176892075,  0.019874445937,  0.603418601918]]

/-- The 63 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 30 × Fin 30) :=
  [(0, 4), (0, 5), (0, 11), (0, 18), (0, 29), (1, 3), (1, 11), (1, 12), (1, 25), (2, 3), (2, 8),
   (2, 10), (2, 13), (2, 22), (3, 20), (3, 22), (4, 11), (4, 20), (4, 27), (4, 29), (5, 6),
   (5, 7), (5, 18), (5, 19), (6, 16), (6, 28), (7, 9), (7, 18), (7, 19), (8, 13), (8, 17),
   (8, 23), (8, 24), (9, 14), (9, 21), (9, 26), (10, 20), (10, 27), (11, 12), (11, 18), (12, 18),
   (12, 25), (12, 26), (13, 17), (13, 21), (13, 22), (14, 17), (14, 19), (14, 21), (15, 21),
   (15, 25), (15, 26), (16, 19), (16, 24), (17, 21), (17, 24), (22, 25), (23, 24), (23, 27),
   (23, 28), (24, 28), (27, 29), (28, 29)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 30) (k : Fin 3) : X₀ i k = (N30.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N30.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 30, i < j → (i, j) ∉ contacts →
    tableInner N30.table i j + 10 ^ 14 < 781551875094897 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 30 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 30 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 29` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `38.5971159538…` degrees, and its cosine is equal to `0.781551875094987`
  up to `9 · 10⁻¹⁴`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 63 pairs. -/
theorem tammes_30_points :
    ∃ X : Fin 30 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      38.5971159538 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 38.5971159539 ∧
      |Real.cos (leastDistance X) - 0.781551875094987| ≤ 9 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N30.tammes30
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 781551875094897) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 4) (by decide) ((mem 0 4 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 38.5971159538) (d₂ := 38.5971159539)
    (r₁ := 0.6736467551683601) (r₂ := 0.6736467551693770) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 4) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes30

end

#print axioms Tammes30.tammes_30_points
