module

public import DCH.Hull.ChartSlotGroveExtractReady
public import DCH.Hull.ChartSlotGroveWindow
import Mathlib.Tactic

/-! Retain the lower report pointer while resolving the separate extractor thread from the published upper slot. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open Merger.Physical.BridgeCode (Script Atom ops)
open SingletonEdit.Upper (side)

def routing : Script 16 9 :=
  ops [.assignment (.copy 0 15),.assignment (.copy 0 1),.assignment (.copy 13 0),
    .read 13 2 9,.read 9 1 2]

structure Carry (v : Layer hs ranks d p H) (w prev : Word) (s : Store 16 9) : Prop where
  lower : s.reg 12=.ptr v.y.addr
  higher : s.reg 13=.ptr v.x.addr
  back : s.reg 14=w
  reply : s.reg 15=prev

theorem Carry.saved {prev : Word} (old : Carry v w prev s) (keep : Saved s t) : Carry v w prev t :=
  ⟨keep.1.trans old.lower,keep.2.1.trans old.higher,keep.2.2.1.trans old.back,keep.2.2.2.trans old.reply⟩

theorem routing_runs (pending : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (passed : JoinDelete.Physical.ReplyCopy.Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower)) :
    ∃u,(routing.code 0).Runs t u 10 t.size ∧ u.heap=t.heap ∧ Carry v w (t.reg 0) u ∧
      u.reg 0=.ptr v.x.addr ∧ u.reg 1=t.reg 0 ∧ u.reg 2=head v.pair.fork.upper := by
  have reg := low.saved.2.1.trans passed.higher
  have live := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) v.top
  have level : Wire.word t.heap v.x.addr 2=some (.ptr v.root) := by
    rw [Wire.word,FingerTree.Code.read,lower_public pending low
      (List.map_append .. ▸ List.mem_append_right _ live)]
    exact (pending.records _ (v.pair.upper live) 2 (.inl (by decide))).trans v.top_level.level
  have start : Wire.word t.heap v.root 1=some (head v.pair.fork.upper) := by
    have frame := lower_copy pending low (v.pair.header List.mem_cons_self)
      (fun hi => header_private v List.mem_cons_self (List.mem_append_left _ hi))
    rw [Wire.word,FingerTree.Code.read,frame]
    exact pending.parent.level.forward.1.trans (congrArg some (by cases v.pair.fork.upper <;> rfl))
  obtain ⟨x,hx,xx⟩ := Option.map_eq_some_iff.mp level
  obtain ⟨y,hy,yy⟩ := Option.map_eq_some_iff.mp start
  let u := ((((t.put 15 (t.reg 0)).put 1 (t.reg 0)).put 0 (.ptr v.x.addr)).put 9
    (.ptr v.root)).put 2 (head v.pair.fork.upper)
  have ev : routing.exec t=some u := by
    simp [routing,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,u,reg,hx,hy,xx,yy]
  exact ⟨u,(routing.sound 0 ev).1,rfl,
    ⟨low.saved.1.trans passed.lower,reg,low.saved.2.2.1.trans passed.back,rfl⟩,rfl,rfl,rfl⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
