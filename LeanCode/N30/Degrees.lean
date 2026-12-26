import N30.Pair
import N30.Clique

/-! # 30 points: the degrees

All degrees are between 4 and 7, or one is 8 and the others are between 4 and 7; every 3-cycle is a tile (`clique`). (As N22/Degrees.lean of worker E.) -/

namespace N30
open Tammes Hull27
variable {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ}

theorem degrees (H : IsHull T c0 Y R g) (s : Sep c0 Y) : (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) ∨
    ∃ a, (T.nbr a).card = 8 ∧ ∀ v, v ≠ a → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := by
  have hi := le_eight H s
  have lo := four_le H s
  by_cases k : ∃ a, (T.nbr a).card = 8
  · obtain ⟨a, ha⟩ := k
    refine Or.inr ⟨a, ha, fun v hv => ⟨lo v, ?_⟩⟩
    have : (T.nbr v).card ≠ 8 := fun h => hv (one_eight H s h ha)
    have := hi v
    omega
  · refine Or.inl fun v => ⟨lo v, ?_⟩
    have : (T.nbr v).card ≠ 8 := fun e => k ⟨v, e⟩
    have := hi v
    omega
end N30
#print axioms N30.degrees
