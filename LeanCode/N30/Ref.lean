import Tammes.RefCase
import N30.RefData
import N30.Statement

/-! # 30 points: the reference configuration exists

Everything in `Tammes30` except the uniqueness. -/

namespace N30
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 63 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 30 → V) : Prop := IsRef table refData.K [] 781551875094897 781551875095077 c X

theorem table_eq : ∀ (i : Fin 30) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 30 → V), IsX c X := refData.exists_ref refData_ok (N := 30) rfl table_eq

variable {c : ℝ} {X : Fin 30 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 30 × Fin 30 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 63 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes30_of_unique (u : ∀ (c : ℝ) (X : Fin 30 → V), IsX c X → ∀ Y : Fin 30 → V, Sep c Y → Congruent Y X) : Tammes30 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N30
#print axioms N30.tammes30_of_unique
