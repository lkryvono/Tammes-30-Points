# The Tammes problem for 30 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=30$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 30 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $38.5971159538\ldots^\circ$, and the 63 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 30 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 30 equal caps that do not overlap: their angular
diameter is then $38.5971159538\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 63 pairs. In the best configuration twelve caps touch five others, twelve
touch four, and six touch three. The arcs that join the centres of touching caps divide the sphere
into 20 triangles, 9 quadrilaterals and 6 pentagons. The best configuration has six symmetries,
all of them rotations: it is not the same as its mirror image up to a rotation. These last
statements are not part of the theorem; they follow from the table and the list of the pairs
below.

![The best configuration of 30 points on the unit sphere, rotating: 30 equal caps around the points, and 63 arcs that join the centres of caps that touch.](Visualization/tammes-30-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{29})$ of 30 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 29}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,29$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{29})$ be the following 30 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,29$.

```math
X^0=\left(\begin{array}{rrr}
0.267105084898 & 0.234911862436 & 0.934596859886\\
-0.568038415764 & -0.603027875882 & 0.560080118488\\
-0.076595376289 & -0.820993341777 & -0.565776529284\\
-0.406432926953 & -0.913680471100 & -0.000522129885\\
0.356201354863 & -0.412908527786 & 0.838228574122\\
0.185064605130 & 0.789747709945 & 0.584850106065\\
0.743510103949 & 0.606018295106 & 0.282726990793\\
-0.404319692049 & 0.865593782861 & 0.295420022499\\
0.386057915723 & -0.423061910720 & -0.819742584843\\
-0.546181757857 & 0.764578535757 & -0.342206297493\\
0.367283595203 & -0.925993382381 & -0.087401467276\\
-0.250298270617 & -0.176045736270 & 0.952028715149\\
-0.786299781030 & 0.018222803216 & 0.617576378916\\
-0.253930845256 & -0.293049814302 & -0.921759693285\\
0.036852164544 & 0.756041317732 & -0.653485611050\\
-0.898042517808 & 0.075933626455 & -0.433305574142\\
0.637184440392 & 0.678472518810 & -0.365610489650\\
0.192521453007 & 0.192688918772 & -0.962188375899\\
-0.341455337754 & 0.464556680083 & 0.817065078993\\
0.149084599971 & 0.987812196414 & -0.044730824586\\
0.040531415207 & -0.873695259278 & 0.484782217389\\
-0.439937487048 & 0.335006943380 & -0.833201869523\\
-0.676056081736 & -0.554380879178 & -0.485396760547\\
0.814385132930 & -0.484100791471 & -0.320036371307\\
0.761566684373 & 0.090924413021 & -0.641676660297\\
-0.937975359822 & -0.337052431116 & 0.081227354047\\
-0.890467036942 & 0.439264201287 & 0.118808322886\\
0.744849654327 & -0.579753377229 & 0.330280205341\\
0.996655790334 & 0.078095547274 & -0.024048307424\\
0.797176892075 & 0.019874445937 & 0.603418601918
\end{array}\right)
```

Let $K$ be the set of the following 63 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,4),\ (0,5),\ (0,11),\ (0,18),\ (0,29),\ (1,3),\ (1,11),\ (1,12),\ (1,25),\\
(2,3),\ (2,8),\ (2,10),\ (2,13),\ (2,22),\ (3,20),\ (3,22),\ (4,11),\ (4,20),\\
(4,27),\ (4,29),\ (5,6),\ (5,7),\ (5,18),\ (5,19),\ (6,16),\ (6,28),\ (7,9),\\
(7,18),\ (7,19),\ (8,13),\ (8,17),\ (8,23),\ (8,24),\ (9,14),\ (9,21),\ (9,26),\\
(10,20),\ (10,27),\ (11,12),\ (11,18),\ (12,18),\ (12,25),\ (12,26),\ (13,17),\ (13,21),\\
(13,22),\ (14,17),\ (14,19),\ (14,21),\ (15,21),\ (15,25),\ (15,26),\ (16,19),\ (16,24),\\
(17,21),\ (17,24),\ (22,25),\ (23,24),\ (23,27),\ (23,28),\ (24,28),\ (27,29),\ (28,29).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{29})$ of 30 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 30 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,29$ and $k=0,1,2$.
3. The least distance satisfies $38.5971159538^\circ\lt d(X)\lt38.5971159539^\circ$ and
   $|\cos d(X)-0.781551875094987|\le9\cdot10^{-14}$.
4. For $0\le i\lt j\le29$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 63 pairs of its points touch each other.

`tammes_30_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase30.lean](Showcase30.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 63 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_30_points :
    ∃ X : Fin 30 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      38.5971159538 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 38.5971159539 ∧
      |Real.cos (leastDistance X) - 0.781551875094987| ≤ 9 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 30 → Point` has the members `Y 0`, …, `Y 29`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 30)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 30 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 30 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 30 → Point) (i j : Fin 30) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 30 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 30)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 30 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_30_points` in
[Showcase30_WithProofs.lean](Showcase30_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.781553$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 30 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 31 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 30 vertices, 84 edges and 56 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 31 points with distances of at least $d_0$, and
  it leaves two kinds of triangulations: every vertex has between four and seven neighbours; or
  one vertex has eight and all others have between four and seven.
* **Closed paths of three edges.** Three vertices that are joined to each other by edges are
  always the corners of one of the triangles. If this is wrong, one considers three such vertices
  for which the angles between the three edges have the smallest possible sum. Then at each of
  them at least three triangles lie between the two edges, and the angle between these edges is
  larger than a right angle. All edges are shorter than $90^\circ$. So by the law of cosines each
  of the three edges is longer than the other two, which is impossible.
* **The costs of the triangles.** The proof assigns a cost to every triangle. The costs are not
  negative, and their sum over all triangles is the same number for all configurations. The
  inequality, applied to a part of the triangulation, gives lower bounds for the cost of all
  triangles at one vertex, at two neighbouring vertices, and at a vertex and all its neighbours.
  These bounds depend only on the numbers of neighbours of the vertices. For example, the
  triangles at a vertex with seven neighbours need almost a quarter of the whole cost. A second
  cost is made for triangulations with many vertices that have four or seven neighbours. The
  numbers of the vertices with four, five, six and seven neighbours satisfy two linear equations,
  which have 127 solutions. Combinations of the bounds show that 98 of the solutions do not occur.
* **The search.** For each of the other 29 solutions a search builds the triangulations triangle
  by triangle. Every vertex has three prices, which depend on the numbers of neighbours of the
  vertex and of its neighbours. The first one comes from the bounds for the costs, the other two
  from prices for the single triangles. For each of the three prices the sum over all vertices has
  a budget, and a partial triangulation whose prices exceed one of the budgets is not continued.
* **Two arguments for a part of a triangulation.** The search also stops when one of two other
  arguments shows that the known part cannot be completed. The first one uses many bounds for the
  costs at the same time: groups of triangles that may overlap get multiples such that no triangle
  is counted too often. The second one is the inequality for a triangulation, applied when only a
  part of the triangles is known. Every known triangle has its own bound, and all unknown
  triangles share one bound, which is corrected by a term for each corner. Neither argument needs
  to know the rest of the triangulation. They end the search in 1,415,842 places.
* **The result of the search.** The finished triangulations are tested once more, with prices for
  the single triangles that depend on the numbers of neighbours of six vertices, the corners of
  the triangle and the vertices opposite to its sides. The inequality remains true if these
  numbers are replaced by any other numbers between four and seven, and most of the finished
  triangulations are excluded by such a replacement. Lean does not trust the program that found
  the steps of the search: the kernel repeats all 427,144,078 steps. Every triangulation that it
  leaves is in a list of 30,180 triangulations, one of which is that of $X$.
* **A vertex with eight neighbours.** For the second kind of triangulations the costs of the
  triangles at this vertex, at its neighbours and at the vertices far away from it leave 57
  possibilities for the numbers of neighbours. The search for these possibilities has 5,879,947
  steps and leaves 1,030 triangulations. For each of them one inequality with weights made for the
  triangulation shows that no configuration has it.
* **The other triangulations.** For 29,995 triangulations of the first list one inequality with
  weights made for the triangulation shows that no configuration has it. For the 184 others
  besides that of $X$ several inequalities and case distinctions shorten the possible intervals
  for the lengths of the edges step by step until nothing is left. Together these are 18,513
  inequalities; three triangulations need 11,908 of them. By a numerical computation these three
  belong to configurations whose least distances are only $0.11^\circ$, $0.12^\circ$ and
  $0.14^\circ$ smaller than that of $X$.
* **The triangulation of $X$.** If $Y$ has the triangulation of $X$, then 11,608 inequalities and
  27 case distinctions on the length of an edge show that the inner products of $Y$ at the 84
  edges lie in one of twelve boxes, that is, in one of twelve lists of intervals. In a box the
  angles at the vertices, which add up to $2\pi$, and bounds for their derivatives restrict the
  inner products at the edges further. Nine of the boxes turn out to be impossible. In the other
  three, after a relabelling of the points, the inner products of $Y$ at the edges differ from
  those of $X$ by at most $1699/500000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Twenty-two
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase30.lean](Showcase30.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase30_WithProofs.lean](Showcase30_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N30/Statement.lean](LeanCode/N30/Statement.lean): the theorem in the form of the
  library, `N30.Tammes30`, with inner products in place of distances.
  [LeanCode/Tammes/LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N30/Proof.lean](LeanCode/N30/Proof.lean): the end of the proof, `N30.tammes30`.
- [LeanCode/N30/Ref.lean](LeanCode/N30/Ref.lean): the existence of the configuration $X$,
  `N30.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [LeanCode/Tammes/Ref.lean](LeanCode/Tammes/Ref.lean).
- [LeanCode/Tammes/GeoMain.lean](LeanCode/Tammes/GeoMain.lean): the convex hull as a
  triangulation, `Tammes.exists_hull`.
- [LeanCode/Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a
  triangulation, `Tammes.Shows.basic`.
  [LeanCode/Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the functions of
  a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N30/More.lean](LeanCode/N30/More.lean): no 31 points (`N30.none31`).
  [LeanCode/N30/Degrees.lean](LeanCode/N30/Degrees.lean): the two kinds of triangulations
  (`N30.degrees`).
- [LeanCode/Tammes/GeoCliqueP.lean](LeanCode/Tammes/GeoCliqueP.lean): three vertices that are
  joined to each other are the corners of a triangle, `Tammes.IsHull.cliqueP`.
  [LeanCode/N30/Clique.lean](LeanCode/N30/Clique.lean): this theorem for 30 points, `N30.clique`.
- [LeanCode/Tammes/StarPatch.lean](LeanCode/Tammes/StarPatch.lean): the lower bounds for the costs
  of the triangles at one vertex, at two neighbouring vertices, and at a vertex and its
  neighbours, `Tammes.Star.Hyp.L_ge`, `Tammes.Star.Hyp.D_ge` and `Tammes.Star.Hyp.R_ge`.
  [LeanCode/Tammes/StarSum.lean](LeanCode/Tammes/StarSum.lean): the combination of the bounds for
  all vertices (`Tammes.Star.sum_Ev`).
  [LeanCode/N30/StarPrices.lean](LeanCode/N30/StarPrices.lean): the three prices of the vertices
  for the 29 solutions that are searched (`N30.Star.C00.s1`, `N30.Star.C00.s2`, `N30.Star.C00.s3`
  and so on), and the 98 solutions that do not occur (`N30.none`).
- [LeanCode/Tammes/CutPack.lean](LeanCode/Tammes/CutPack.lean) and
  [LeanCode/Tammes/CutAngle.lean](LeanCode/Tammes/CutAngle.lean): the two arguments for a part of
  a triangulation, `Tammes.Cut.pack` and `Tammes.Cut.angle`.
  [LeanCode/N30/Cuts.lean](LeanCode/N30/Cuts.lean): they never apply to a part of a triangulation
  that belongs to a configuration (`N30.nocuts`).
- [LeanCode/Tammes/BigUnit.lean](LeanCode/Tammes/BigUnit.lean): the search is sound
  (`Tammes.Big.W.unit_shut`). `N30.search` and `N30.search8`: its results for the two kinds. The
  data of the searches are in the folder `LeanCode/N30/B`, which `unpack.py` writes.
- [LeanCode/Tammes/StarHub.lean](LeanCode/Tammes/StarHub.lean): the possible numbers of neighbours
  around a vertex with eight neighbours, `Tammes.Star.hub_words`.
- [LeanCode/Tammes/Cert.lean](LeanCode/Tammes/Cert.lean): a triangulation is excluded by one
  inequality (`Tammes.SOut.of_cert`).
  [LeanCode/Tammes/MainRun.lean](LeanCode/Tammes/MainRun.lean): the steps that shorten the
  intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [LeanCode/Tammes/CertSplit.lean](LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [LeanCode/Tammes/LocQuick.lean](LeanCode/Tammes/LocQuick.lean):
  the restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
- `LeanCode/N30/C0.lean` (written by `unpack.py`): the other triangulations are excluded
  (`N30.out`). [LeanCode/N30/Near.lean](LeanCode/N30/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N30.near`).
- [LeanCode/N30/Loc.lean](LeanCode/N30/Loc.lean): uniqueness in this neighbourhood,
  `N30.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [LeanCode/Tammes/LocUnique.lean](LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase30.lean](Showcase30.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase30_WithProofs.lean](Showcase30_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code: the library `Tammes` with the definitions, the checkers and the theorems that do not depend on the number of points (231 modules), and the 23 readable modules of the proof for 30 points. |
| [Certificates](Certificates) | The data of the certificates: 3,779 further Lean modules in 28 compressed archives, 809 MB together, for the tables of the functions of a side, the numbers of neighbours, the costs of the triangles, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. |
| [unpack.py](unpack.py) | Writes the data of the certificates into `LeanCode/N30` and compares all modules with their SHA-256 values. |
| [Visualization](Visualization) | The animation above, an SVG file of 486 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the data of the certificates and to compile
both showcase files with everything that they import, run

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase30.lean` produces one expected `sorry` warning. `unpack.py` compares all modules with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. `LEAN_NUM_THREADS` is the number of modules that are compiled at a time.

A complete build on Linux compiles the 4,035 modules of this repository on top of Mathlib in 100.2
hours of CPU time, in less than four hours on a changing number of processors, and no module needs
more than 12.8 GB of memory. The program `leanchecker` of Lean has sent the compiled modules
through the kernel once more, in 106.9 hours of CPU time, and accepted all of them. These figures
were measured on a computer cluster that ran other jobs. The unpacked and compiled repository
needs 10.4 GB of disk space, without Mathlib.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `30` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. The largest difference is the way to the triangulations. The reference proof
excludes most of its 234,158 patterns of the numbers of neighbours, and a program for the
generation of graphs lists all 9,123,938,106 triangulations that belong to the others. Here prices
and the two arguments for a part of a triangulation exclude most triangulations before they are
complete, and no list of all triangulations is needed. The separate search for the largest term of
every triangle is replaced by tables that are common to all triangles, and the steps in the
neighbourhood of the best configuration, with a Taylor expansion at the end, by comparisons of the
angle sums. All weights are new.
