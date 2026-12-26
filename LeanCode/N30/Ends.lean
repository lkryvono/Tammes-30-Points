import N30.LrB0

/-! # 30 points: the 12 boxes at the ends of the tree of the reference lie in its neighbourhood (worker D, written by work/d/ends3.py)

The boxes are those of cert/work/x5/n30/ref64/0.json, in the labels of `faces`. -/

noncomputable section
namespace N30
open Tammes Tammes.Loc.K N30.Lr

/-- the boxes -/
def ends : List ℕ := ends0

theorem ends_near : ∀ B ∈ ends, Good B :=
  all0

/-- **`near` from the tree of boxes**: `into0` is the theorem about the tree, its boxes at the end have to be among `ends`. -/
theorem near_of {B : ℕ} {Xs : List ℕ} (root : CertK.rootOK 30 B = true) (into0 : CertK.Into c0 faces B Xs) (h : ∀ X ∈ Xs, X ∈ ends) :
    ∀ c : ℝ, c ≤ 781551875095077 / 10 ^ 15 → SNear c0 c edges faces prod (1699 / 500000) := fun c hc =>
  have cc : c ≤ chi := hc.trans (by unfold chi; norm_num)
  near_of_into' (by unfold c0; norm_num) (CertK.Same.refl _) root into0 (c_le_c0 hc) fun B hB Y σ s r => ends_near B (h B hB) Y σ (s.mono cc) r

end N30
end
#print axioms N30.near_of
