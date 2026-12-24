module
public import DCH.Unified.Merger.SpineFront.PackCut
public import DCH.Unified.Merger.SpineFront.PinEffect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open TaggedLane

def LocatorData (h : Heap) (d : Bool) (v : Loc) :=
  ∃ row, h.lookup v.addr = some row ∧ row 0 = optPtr v.base ∧
    row 4 = TieBookWrapper.bit d ∧ row 5 = .ptr v.node ∧ row 2 = .ptr v.cache

namespace LocatorData
variable {h k : Heap} {v : Loc} {d : Bool} {vs : List Loc} {e : Option Endpoints}

theorem move (md : LocatorData h d v) (same : k.lookup v.addr = h.lookup v.addr) :
    LocatorData k d v := by
  unfold LocatorData
  rw [same];exact md

theorem write (md : LocatorData h d v) (o : Option ℕ) (j : Fin 10) (w : Word)
    (ok : j ≠ 0 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 2) : LocatorData (updField h o j w) d v := by
  obtain ⟨_,lk,base,side,node,ptr⟩ := md
  obtain ⟨_,rd,fields⟩ := read_update lk o j w
  exact ⟨_,rd,by simp [fields,ok.1.symm,ok.2.1.symm,ok.2.2.1.symm,ok.2.2.2.symm,base,side,node,ptr]⟩

theorem pair (md : LocatorData h d v) {a : Pair} (b : Pair) (ne : v.addr ≠ a.node) :
    LocatorData (joinPair h a b) d v := by
  unfold joinPair
  apply write _ _ _ _ (by decide)
  apply move (md.write (some a.loc) 1 (.ptr b.loc) (by decide) |>.write
    (some b.loc) 3 (.ptr a.loc) (by decide))
  exact updField_lookup_ne _ _ (mt Option.some.inj ne.symm)

theorem link (md : LocatorData h d v) {a b : Loc} (c : Caps vs e)
    (l : v.addr ≠ a.node) (off : ∀ w ∈ vs, v.addr ≠ w.node) :
    LocatorData (linked h (pins a) (pins b) e) d v := by
  cases e with
  | none => exact md.pair _ l
  | some e =>
    obtain ⟨_,⟨w,m,eq⟩,_⟩ := c
    rw [linked,eq]
    exact (md.pair _ (a:=pins a) l).pair _ (off w m)

end LocatorData
end DCH.Unified.Merger.SpineFront
