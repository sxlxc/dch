module
public import DCH.Unified.Merger.SpineFront.Passage
import Mathlib.Tactic

/-! The two optional writes affect only fields 8 and 9 of the old owner.
They preserve the cache words of every other cut, including adjacent cuts. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

def value (w : Option Loc) := optPtr (w.map Loc.cache)
def target (p : Loc) (w : Option Loc) := if w = none then none else p.shortcut
def update (h : Heap) (p : Loc) (a b : Option Loc) :=
  updField (updField h (target p a) 8 (value a)) (target p b) 9 (value b)

def patch (h : Heap) (lo p hi : Loc) (vs : List Loc) :=
  update h p (picked lo p hi vs false) (picked lo p hi vs true)

def complete (h : Heap) (lo p hi : Loc) (vs : List Loc) :=
  patch (repaired h lo p hi vs) lo p hi vs

variable {p lo hi : Loc} {vs : List Loc} {g h : Heap} {a b : Option Loc} {j : ℕ}
  {r : Row} {east : Bool} {c : Cut} {l t : Loc}

theorem target_some : target p a = some j ↔ p.shortcut = some j ∧ a ≠ none := by
  unfold target
  split <;> simp_all

theorem patch_keys : (patch h lo p hi vs).keys = h.keys := by simp [patch,update]
theorem complete_keys : (complete h lo p hi vs).keys = h.keys := by
  rw [complete,patch_keys,repaired,retarget_keys]

theorem patch_ne (ne : p.shortcut ≠ some j) :
    (patch h lo p hi vs).lookup j = h.lookup j := by
  have off (u) : target p u ≠ some j := fun e => ne (target_some.mp e).1
  rw [patch,update,updField_lookup_ne _ _ (off _),updField_lookup_ne _ _ (off _)]

theorem read (look : h.lookup j = some r) (lo p hi : Loc) (vs : List Loc) :
    ∃ z, (patch h lo p hi vs).lookup j = some z ∧
      (∀ k : Fin 10, k ≠ 8 → k ≠ 9 → z k = r k) ∧
      ∀ d : Bool, z (if d then 9 else 8) =
        if p.shortcut = some j ∧ picked lo p hi vs d ≠ none then value (picked lo p hi vs d)
        else r (if d then 9 else 8) := by
  obtain ⟨_,rd,u⟩ := read_update look (target p (picked lo p hi vs false)) 8 (value (picked lo p hi vs false))
  obtain ⟨_,get,w⟩ := read_update rd (target p (picked lo p hi vs true)) 9 (value (picked lo p hi vs true))
  refine ⟨_,get,fun k h8 h9 => by simp [u,w,h8,h9],?_⟩
  intro d
  cases d <;> simp +decide [w,u,target_some]

theorem pinned (pin : PinnedRow h c l t)
    (left : p.shortcut ≠ some c.left.cache) (right : p.shortcut ≠ some c.right.cache)
    (lo hi : Loc) (vs : List Loc) :
    PinnedRow (patch h lo p hi vs) c
      (if p.shortcut = some c.addr then (picked lo p hi vs false).getD l else l)
      (if p.shortcut = some c.addr then (picked lo p hi vs true).getD t else t) := by
  obtain ⟨⟨l0,r0⟩,r,rd,u,v,l8,t9⟩ := pin
  obtain ⟨z,get,low,high⟩ := read rd lo p hi vs
  refine ⟨⟨(patch_ne left).trans l0,(patch_ne right).trans r0⟩,
    z,get,(low 0 (by decide) (by decide)).trans u,(low 1 (by decide) (by decide)).trans v,?_,?_⟩
  · have eq := high false
    change z 8 = if p.shortcut = some c.addr ∧ picked lo p hi vs false ≠ none then _ else r 8 at eq
    rw [eq,l8]
    cases picked lo p hi vs false <;> by_cases e : p.shortcut = some c.addr <;> simp [e,value,optPtr]
  have eq := high true
  change z 9 = if p.shortcut = some c.addr ∧ picked lo p hi vs true ≠ none then _ else r 9 at eq
  rw [eq,t9]
  cases picked lo p hi vs true <;> by_cases e : p.shortcut = some c.addr <;> simp [e,value,optPtr]

end Passage
end DCH.Unified.Merger.SpineFront
