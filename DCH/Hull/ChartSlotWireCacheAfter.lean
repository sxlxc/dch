module

public import DCH.Hull.ChartSlotWireCacheProtect
import Mathlib.Tactic

/-! Both fresh merger directories are fully readable at the first return of the actual packed program. This includes all source cells, permanent handles, visibility bits and side information. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Merger.Physical.SharedHandle.Alignment (Item addresses)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {node : ℕ} {p : Point} {caller : Descent.Machine}

theorem after_return {I : Merger.Inputs} {es : List Item} {regs : FingerTree.Code.Registers}
    (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,K⟩ I dir l r A B es)
    (sent : Descent.Sent d p K J node i n caller)
    {rows : List ℕ} (off : Descent.Protected K rows i n)
    (incl : ∀a∈[dir,l,r]++addresses A B++es.map Item.addr,a∈rows) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨regs,J⟩ I dir l r A B es :=
  ready_read old (fun _ ha f _ ne _ => sent.protected_ off _ (incl _ ha) f ne)
    (fun _ hc => sent.payload (Merger.Physical.SharedHandle.Retained.payload_old old hc).2)

structure Reopened (q : Mounted H K d S T A B l r child leaf root) (J : Rows 9) : Prop where
  low : let c := q.fork.lowerCache
        Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,J⟩
          (JoinDelete.inputsAt false S T) q.fork.childDir c.l c.r c.a c.b c.entries
  high : let c := q.fork.upperCache
         Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,J⟩
           (JoinDelete.inputsAt false (S∪T) ∅) q.fork.topDir c.l c.r c.a c.b c.entries

theorem Mounted.reopen (q : Mounted H K d S T A B l r child leaf root)
    (lhs : Paths H l A) (rhs : Paths H r B) (hx : x∈q.fork.upper)
    (path : Vertical K (d.base p) root x.addr n)
    (sent : Descent.Sent d p K J root x.addr n caller) : Reopened q J := by
  have off := q.protected_ lhs rhs hx path
  exact ⟨after_return q.lower_ready sent off (fun _ ha => List.mem_append_left _ ha),
    after_return q.upper_ready sent off (fun _ ha => List.mem_append_right _ ha)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
