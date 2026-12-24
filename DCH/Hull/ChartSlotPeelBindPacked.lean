module

public import DCH.Hull.ChartSlotPeelBindRename
import Mathlib.Tactic

/-! Run the native owner pass in the same packed memory as the completed primary erase. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names} {h h' : Lift.Host 16}
namespace Bind

theorem packed (initial : Lift.Start h m frame H mate) (book : Seal.Book H leaf Y)
    (hull : JoinVisibility.HullList d H (vertexFinset S) Y)
    (arg : h.reg 12=.ptr leaf) (root : h.reg 15=.ptr node) :
    ∃h' k J next owner,(Lift.program program).Runs h h' (154*Y.length+217) h'.size ∧
      Lift.Start h' k frame J next ∧ Kept H m mate J k next ∧
      Result d (Lift.window h H) (Lift.window h' J) Y owner node ∧ h'.size=h.size+2 := by
  obtain ⟨dst,owner,go,stored⟩ := runs (a:=Lift.window h H) book hull arg root
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated grows go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready grows
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have total := post.size
  have size := stored.size
  have actual : b.size=h.size+2 := by omega
  exact ⟨b,k,J,next,g owner,run.mono (by omega) (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,
    stored.rename hull.chain (initial.ready.2 15 _ root)
      post.image post.held initial.ready.1 eq,actual⟩

open SingletonEdit (small)
def prep : Fragment := .seq Seal.prepare (ops [.assignment (.copy 36 12),.assignment (.copy 4 15)])
def prepared (s : Machine) := ((Seal.prepared s).put 12 (s.reg 36)).put 15 (s.reg 4)

def call : Descent.Program := .seq 0 (prep.code 0) ((Lift.program program).bank 19)
def window (s : Machine) (H : Rows 9) := Lift.window (small s) H

def Saved (s u : Machine) :=
  u.reg 19=s.reg 5 ∧ u.reg 21=s.reg 10 ∧ u.reg 23=s.reg 12 ∧
    u.reg 24=s.reg 13 ∧ u.reg 26=s.reg 14

set_option maxRecDepth 4096 in
theorem call_runs (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (book : Seal.Book H leaf Y) (hull : JoinVisibility.HullList d H (vertexFinset S) Y)
    (arg : s.reg 36=.ptr leaf) (root : s.reg 4=.ptr node) (live : node∈H.keys) :
    ∃t k J next owner,call.Runs s t (154*Y.length+268) t.size ∧
      Lift.Start (small t) k frame J next ∧ Kept H m mate J k next ∧ Saved s t ∧
      Result d (window (prepared s) H) (window t J) Y owner node ∧ t.size=s.size+2 := by
  have ev : prep.exec s=some (prepared s) := rfl
  have init := (prep.sound 0 ev).1
  have initial : Lift.Start (small (prepared s)) m frame H mate := by
    have no : Lift.Live H .nil := by intro _ eq;cases eq
    have here : Lift.Live H (s.reg 4) := by
      rw [root];intro i eq;cases Word.ptr.inj eq;exact live
    have header : Lift.Live H (s.reg 36) := by
      rw [arg];intro i eq;cases Word.ptr.inj eq;exact read_live book.idle
    refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
    intro i;fin_cases i <;> first | exact no | exact here | exact header

  obtain ⟨b,k,J,next,owner,run,post,kept,result,size⟩ :=
    packed initial book hull arg root
  let file := Store.extra (R:=18) (K:=19) (prepared s)
  let u := b.extend file
  have bank := (Lift.program program).bank_runs file run
  unfold small file at bank
  rw [Store.extend_base] at bank
  have full_ := Routine.seq_runs 0 init bank
  have time : prep.cost≤50 := by decide
  have le : s.size≤b.size := run.input_size
  have base : small u=b := by
    unfold small u
    rw [Store.base_extend]
  refine ⟨u,k,J,next,owner,full_.mono (by omega) ?_,by rw [base];exact post,kept,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,?_,size⟩
  · change max s.size b.size≤b.size;omega
  rw [window,window,base];exact result

end Bind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
