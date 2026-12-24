module

public import DCH.Merger.Machine.ScanPivotNativePortRun
import Mathlib.Tactic

/-! Open the actual slot, determine the edited side, and retain the exact session and packet ownership across a composite Replace call. Both directions use the same operation. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


open History
local notation "afterBook_" => (Symbolic.successor bank.paper.base book I target_ ans.state.base)
variable {links : Table ans.state} {before after : State} {e : Request}

structure Dispatch (bank : Store) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (ans : CallResult ResidentState) (links : Table ans.state) (t : Local) : Prop where
  action : ∃u,(Init.openSlot.code 0).Runs s u 7 s.size ∧
    (Comparison.equal 2 3).target u=some d ∧ Run bank u d id L ans links t

theorem step (session : Session D h s.heap dir l r A B I start)
    (prior : Good bank I start book)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (manager : Books.ops.replace bank.paper d (book.locate p) L ans) :
    ∃links t C E loc,
      Dispatch bank s d (book.locate p) L ans links t ∧
      Good ⟨ans.state,links⟩ target_ loc afterBook_ ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      (∃reg es, Ready ⟨reg,s.heap⟩ I dir l r A B es ∧ OutputOwned s t dir l r A B es) := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := Init.openSlot_exec ready rfl slot
    (by rw [arg];exact entry.field) legal away
  obtain ⟨links,t,loc,go,good,out,frame⟩ := run (s:=u) prior (heap ▸ session.resident)
    ready heap names (arg ▸ handle) root (by rw [pkt,heap];exact packet)
    legal away dis private_ manager
  have result := Init.Result_transport (s':=s) ready ready rfl heap out
  obtain ⟨C,E,done_⟩ := History.advance session ready names result
  refine ⟨links,t,C,E,loc,⟨u,(Init.openSlot.sound 0 open_).1,test,go⟩,good,done_,
    reg,es,ready,?_⟩
  exact Init.Owned_transport ready ready rfl heap frame

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : State) (bank : Store) (book : LocatorTable) (e : Request)
    (ans : CallResult ResidentState) (links : Table ans.state)
    (after : State) (s t : Local) (i : ℕ) : Prop where
  old : before.Valid D h dir l r
  prior : Good bank before.input before.loc book
  eligible : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  manager : Books.ops.replace bank.paper e.side (book.locate e.point) e.packet ans
  issued : ∃reg es,Ready ⟨reg,s.heap⟩ before.input dir l r before.a before.b es ∧
    OutputOwned s t dir l r before.a before.b es
  execution : Dispatch bank s e.side (book.locate e.point) e.packet ans links t
  changed : Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point
    e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input
  valid : after.Valid D h dir l r
  next : Good ⟨ans.state,links⟩ after.input after.loc
    (Symbolic.successor bank.paper.base book before.input (e.next before.input) ans.state.base)

theorem invoke (old : before.Valid D h dir l r) (prior : Good bank before.input before.loc book)
    (eligible : Accepted e D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap)
    (manager : Books.ops.replace bank.paper e.side (book.locate e.point) e.packet ans) :
    ∃links after t,Invoked D h dir l r before bank book e ans links after s t i := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old
  obtain ⟨packet,private_⟩ := eligible.receive session
  obtain ⟨links,t,C,E,loc,go,next_,out,issued⟩ := step session prior slot (heap ▸ entry)
    (head ▸ packet) eligible.edit eligible.away eligible.exclusive private_ manager
  exact ⟨links,⟨t.heap,e.next before.input,C,E,loc⟩,t,old,prior,eligible,entry,slot,head,heap,
    manager,issued,go,out,rfl,rfl,out.next,next_⟩

theorem Invoked.survives (call : Invoked D h dir l r before bank book e ans links after s t i)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
