module

public import DCH.Hull.ChartSlotGroveIndexReceipt
public import DCH.Hull.ChartSlotGroveIndexClimb
import Mathlib.Tactic

/-! Both stored merger caches after one indexed climb of the visible path. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

/-- The two calls, public installation and private tables all concern the same
lists of returned occurrences. The stored anchors refer to the actual
child's post-update thread and the unchanged sibling. -/
theorem Went.cache_pair (run : Went v w s c skipped) :
    ∃Z,∃a t b u e : Store 16 9,∃X Y P Q U V loc name lo up pre post lhs rhs K,
      Thread s.heap v.nodeOf Z ∧
      PacketCopy.FreshPacket d s.heap a.heap (packet v.chosen.lines p) (a.reg 1) ∧
      Extends s.heap a.heap ∧
      Resolved v w a u skipped ∧
      Lower v a t skipped loc ∧ b.heap=t.heap ∧
      Upper v b u name ∧ Carry v w (t.reg 0) u ∧
      Patched v w a u e X Y lo up pre post lhs rhs K ∧ Scanned e.heap c.heap (X++Y) ∧
      ReturnLinks.Paired c.heap X Y v.child v.root ∧
      Below c.heap (Left v Z) (Right v Z) X ∧
      Caches v a.heap c.heap X Y (Left v Z) (Right v Z) P Q U V loc name := by
  obtain ⟨Z,a,rows,pkt,more,e,u,X,Y,lo,up,pre,post,lhs,rhs,K,res,anchored,put,scan,links,below⟩ :=
    run.caches
  obtain ⟨m,t,b,loc,name,W,low,heap,high,carry,prior,update⟩ := anchored
  obtain ⟨P,Q,U,V,saved⟩ := retained_caches res low heap high carry prior update put scan
  exact ⟨Z,a,t,b,u,e,X,Y,P,Q,U,V,loc,name,lo,up,pre,post,lhs,rhs,K,
    rows,pkt,more,res,low,heap,high,carry,put,scan,links,below,saved⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
