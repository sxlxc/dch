module

public import DCH.Hull.ChartSlotGroveParent
public import DCH.Hull.ChartSlotGroveInvoice
import Mathlib.Tactic

/-! The actual returned occurrence interval supplies exactly the packet required by the next caller. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

structure Window (d : JoinDelete.Physical.Directory) (p : Point) (S : Finset Point) (node : ℕ)
    (s : ExtractorMove.Mem) : Prop where
  header : s.reg 4=.ptr node
  stored : ∃pre xs post : List Merger.Physical.Cell,
    SingletonEdit.Counted s.heap node (pre++xs++post) ∧
    JoinVisibility.HullList d s.heap (S.erase p) (pre++xs++post) ∧
    xs.map Merger.Physical.Cell.point=packet S p ∧
    s.reg 0=firstWord xs (headAddr post) ∧ s.reg 1=ptr (headAddr post)

theorem Window.rows (win : Window d p S node src) :
    ∃pre xs post : List Merger.Physical.Cell,
      Thread src.heap node (pre++xs++post) ∧ xs.map Merger.Physical.Cell.point=packet S p ∧
      (∀c∈xs,c.base=d.base c.point) ∧ src.reg 0=firstWord xs (headAddr post) ∧
        src.reg 1=ptr (headAddr post) := by
  obtain ⟨a,b,c,cnt,hull,ord,lo,hi⟩ := win.stored
  exact ⟨a,b,c,cnt.chain,ord,fun x hx =>
    hull.handles x (List.mem_append_left _ (List.mem_append_right _ hx)),lo,hi⟩

theorem Destination.leftover (e : Destination hs ranks d p K) :
    e.scene.lines.erase p =
      (if e.scene.side then e.scene.leftBlock.lines else e.scene.rightBlock.lines) := by
  have one := e.scene.single e.terminal
  have away := e.scene.other_side
  unfold Layer.lines
  cases h : e.scene.side <;> rw [h] at one away <;> simp only [Bool.false_eq_true,ite_false,ite_true] at one away ⊢
  · rw [one,Finset.erase_union_distrib,Finset.erase_singleton,Finset.empty_union,Finset.erase_eq_of_notMem away]
  · rw [one,Finset.erase_union_distrib,Finset.erase_singleton,Finset.union_empty,Finset.erase_eq_of_notMem away]

theorem Destination.Complete.window (old : e.Complete s t L)
    (heap : src.heap=L) (lo : src.reg 0=t.reg 0) (hi : src.reg 1=t.reg 1)
    (root : src.reg 4=t.reg 4) :
    Window d p e.scene.lines e.scene.root src := by
  obtain ⟨_,_,_,_,_,pre,post,xs,_,_,_,_,_,_,out,_,hull,_,_,reply,_,_,left,right,_,addr⟩ :=
    old.result.stored
  refine ⟨root.trans addr,pre,xs,post,heap.symm ▸ out,?_,reply.trans e.reply,lo.trans left,hi.trans right⟩
  rw [heap,e.leftover]
  exact hull

theorem Window.pass (win : Window d p v.chosen.lines v.nodeOf src)
    (top : Dormant v src.heap w) (curr : src.reg 8=.ptr v.y.addr) :
    let xs := packet v.chosen.lines p
    ∃t,ReplyCopy.relay.Runs src t (8*xs.length+30) (src.size+xs.length) ∧
      PacketCopy.FreshPacket d src.heap t.heap xs (t.reg 1) ∧ ForkPath.Packet d t.heap xs (t.reg 1) ∧
      Extends src.heap t.heap ∧ Dormant v t.heap w ∧
      ReplyCopy.Passed t v.y.addr v.x.addr v.child w (Merger.Physical.head v.pair.fork.lower) := by
  obtain ⟨pre,xs,post,th,pts,bases,first,right⟩ := win.rows
  obtain ⟨t,run,fresh,call,more,ready⟩ :=
    ReplyCopy.relay_runs src th first right win.header bases curr top.forward
  rw [pts] at fresh call
  have len := congrArg List.length pts
  rw [List.length_map] at len
  rw [len] at run
  refine ⟨_,run,fresh,call,more,top.grow ?_,ready⟩
  intro i hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
  exact (more _ _ rd).trans rd.symm

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
