module

public import DCH.Hull.ChartSlotGroveWindow
import Mathlib.Tactic

/-! One step of the physical return. The backward link selects the caller and the edited operand of that same caller. -/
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

theorem Stack.grow (path : Stack hs ranks d p L H node x w S K j z back T n)
    (more : Extends L D) : Stack hs ranks d p D H node x w S K j z back T n := by
  induction path with
  | done => exact .done
  | push v top tail ih =>
    refine .push v (top.grow ?_) ih
    intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact (more _ _ rd).trans rd.symm

structure Returning (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9) (node : ℕ)
    (x : Merger.Physical.Cell) (S : Finset Point) (n : ℕ) (T : Finset Point)
    (src : ExtractorMove.Mem) : Prop where
  up : ∃K j z,Stack hs ranks d p src.heap H node x .nil S K j z (src.reg 8) T n ∧
    Window d p T j src

theorem Replaced.returning (res : Replaced hs ranks d p H node x n s t L e S)
    (heap : src.heap=L) (lo : src.reg 0=t.reg 0) (hi : src.reg 1=t.reg 1)
    (root : src.reg 4=t.reg 4) (prev : src.reg 8=t.reg 8) :
    Returning hs ranks d p H node x S n e.scene.lines src := by
  obtain ⟨a,out⟩ := res.run
  refine ⟨e.heap,e.scene.root,e.scene.x,?_,out.window heap lo hi root⟩
  rw [heap,prev,res.parent]
  exact res.trace.stack out

theorem Returning.atRoot (cur : Returning hs ranks d p H node x S 0 T src) :
    src.reg 8=.nil ∧ T=S ∧ Window d p S node src := by
  obtain ⟨_,_,_,path,win⟩ := cur.up
  obtain ⟨finish,rfl,_,rfl,_⟩ := path.empty
  exact ⟨finish,rfl,win⟩

structure PreparedParent (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9) (node : ℕ)
    (x : Merger.Physical.Cell) (S : Finset Point) (n : ℕ) (T : Finset Point)
    (src dst : ExtractorMove.Mem) : Prop where
  fresh : PacketCopy.FreshPacket d src.heap dst.heap (packet T p) (dst.reg 1)
  copy : ForkPath.Packet d dst.heap (packet T p) (dst.reg 1)
  kept : Extends src.heap dst.heap
  parent : ∃J,∃v : Layer hs ranks d p J,∃w,
    Stack hs ranks d p dst.heap H node x .nil S J v.root v.x w v.lines n ∧
    Dormant v dst.heap w ∧ T=v.chosen.lines ∧
    ReplyCopy.Passed dst v.y.addr v.x.addr v.child w (Merger.Physical.head v.pair.fork.lower)

theorem Returning.forward (cur : Returning hs ranks d p H node x S (n+1) T src) :
    src.reg 8≠.nil ∧ ∃dst,
      ReplyCopy.relay.Runs src dst (8*(packet T p).length+30) (src.size+(packet T p).length) ∧
      PreparedParent hs ranks d p H node x S n T src dst := by
  obtain ⟨K,j,z,path,win⟩ := cur.up
  obtain ⟨J,v,w,stack,top,back,chosen,_,eq,_⟩ := path.pop
  rw [chosen,eq] at win
  obtain ⟨dst,run,fresh,copy,kept,after,passed⟩ := win.pass top back
  rw [chosen]
  exact ⟨by rw [back];simp,dst,run,fresh,copy,kept,J,v,w,stack.grow kept,after,rfl,passed⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
