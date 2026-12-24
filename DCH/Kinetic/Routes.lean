module

public import DCH.Kinetic.EpochCosts

/-! Leaf enumeration for reserving the tournament at epoch creation.
Proof computations can enumerate the finite leaf index type. -/

@[expose] public section

namespace DCH.Kinetic.Tournament

def routes : (h : ℕ) → List (Route h)
  | 0 => [.endPath]
  | h+1 => (routes h).map .left ++ (routes h).map .right

theorem route_mem {h} (i : Route h) : i ∈ routes h := by
  induction i with
  | endPath => simp [routes]
  | left i ih => simp [routes,ih]
  | right i ih => simp [routes,ih]

theorem routes_nd (h : ℕ) : (routes h).Nodup := by
  induction h with
  | zero => simp [routes]
  | succ h ih =>
    refine List.nodup_append.mpr ⟨ih.map (fun _ _ e => Route.left.inj e),ih.map (fun _ _ e => Route.right.inj e),?_⟩
    intro a ha b hb e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    cases e

theorem routes_len (h : ℕ) : (routes h).length = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [routes,ih,pow_succ]; omega

instance {h} : Fintype (Route h) := Fintype.ofList (routes h) route_mem

def Cache.filled {α : Type} (a : α) : (h : ℕ) → Cache α h
  | 0 => .leaf a
  | h+1 => .node (filled a h) (filled a h)

@[simp] theorem Cache.get_filled {α h} (a : α) (i : Route h) : (filled a h).get i = a := by
  induction i <;> first | rfl | assumption

end DCH.Kinetic.Tournament
