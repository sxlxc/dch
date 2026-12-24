module

public import DCH.Hull.ChartSlotPeelAnswerMark
import Mathlib.Tactic

/-! The charged packet pass runs in packed memory without allocating a second report. -/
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

open Merger.Physical.SourceSplice (build_chain chain_fields)
open Merger.Physical.SharedHandle (base_copy)
open Prepare.Operand.Index
variable {bs : List Bill} {ps : List Point}
namespace Answer

open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem}

open Lift (Host Start window)
variable {h h' : Host 16} {G : Rows 9}

theorem Mark.ext (change : Mark A H J) (old : Extends G H)
    (fresh : ∀i∈A.map Cell.addr,i∉G.keys) : Extends G J := by
  intro i v rd
  have off : i∉A.map Cell.addr := fun hi => fresh i hi (Finmap.mem_of_lookup_eq_some rd)
  exact Merger.Physical.SharedHandle.Creation.lookup_of_fields fun f =>
    (change.same _ _ (.inl off)).trans (Option.map_eq_some_iff.mpr ⟨_,old _ _ rd,rfl⟩)

theorem packed (initial : Lift.Start h m frame H mate)
    (left : Extends G H) (out : Upward.External d G H ps (h.reg 2)) :
    ∃h' k J next,(Lift.program program).Runs h h' (126*ps.length+140) h.size ∧
      Lift.Start h' k frame J next ∧ Kept H m mate J k next ∧ Extends G J ∧
      Held d J ps (h'.reg 2) ∧ h'.reg 4=h.reg 4 ∧ h'.reg 2=h.reg 2 ∧ h'.size=h.size := by
  obtain ⟨A,pos,ch,order,bases,_,fresh,_⟩ := out
  have len : A.length=ps.length := by simpa using congrArg List.length order
  obtain ⟨dst,go,size,change,top,head_⟩ := runs (a:=Lift.window h H) ch pos

  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have held (i) (hi : i∈dst.heap.keys) : g i=i := post.held _ (change.keys ▸ hi)
  have ext := Lift.retained post.image (Extends.refl dst.heap) opened.1 held
  have total := post.size
  have first : b.reg 2=h.reg 2 := by
    change b.reg (Lift.reg 2)=_
    rw [post.heap.ports,HeapFrame.row_apply,head_]
    exact Lift.live_fixed (initial.ready.2 2) post.held
  refine ⟨b,k,J,next,run.mono (by omega) (by simp),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,
    (change.ext left fresh).trans ext,?_,?_,first,by omega⟩
  · exact Held.more (H:=dst.heap)
      ⟨A,first.trans pos,change.chain ch,order,bases,change.off⟩ ext
  change b.reg (Lift.reg 4)=_
  rw [post.heap.ports,HeapFrame.row_apply,top]
  exact Lift.live_fixed (initial.ready.2 4) post.held

open SingletonEdit (small)
open Upward (restore restored)

def prepare : Fragment := .seq
  (ops [.assignment (.copy 2 0),.assignment (.clear 1),.assignment (.clear 8)])
  (.seq loadCaller (assign (.copy 0 2)))
def prepared (s : Machine) :=
  (loadedCaller (((s.put 0 (s.reg 2)).put 1 .nil).put 8 .nil)).put 2 (s.reg 2)

def call : Descent.Program :=
  .seq 0 (prepare.code 0) (.seq 0 ((Lift.program program).bank 19) (restore.code 0))

set_option maxRecDepth 4096 in
theorem call_runs (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (root : s.reg 4=.ptr node) (live : node∈H.keys)
    (left : Extends G H) (out : Upward.External d G H ps (s.reg 2)) :
    ∃t k J next,call.Runs s t (126*ps.length+202) s.size ∧
      Descent.Ready t J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends G J ∧ Cleanup.Safe s t ∧ Held d J ps (t.reg 2) ∧
      t.reg 4=.ptr node ∧ t.reg 2=s.reg 2 ∧ t.size=s.size := by
  have ev : prepare.exec s=some (prepared s) := rfl
  have init := (prepare.sound 0 ev).1
  have initial : Lift.Start (small (prepared s)) m frame H mate := by
    have no : Lift.Live H .nil := by intro _ eq;cases eq
    have here : Lift.Live H (s.reg 4) := by
      rw [root];intro i eq;cases Word.ptr.inj eq;exact live
    have arg : Lift.Live H (s.reg 2) := by
      obtain ⟨A,pos,ch,_⟩ := out
      rw [pos];intro i eq
      cases A with
      | nil => cases eq
      | cons y ys =>
        cases Word.ptr.inj (show Word.ptr y.addr=.ptr i from eq)
        exact read_live (Chain.hasPayload ch List.mem_cons_self).1
    refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
    intro i;fin_cases i <;> first | exact no | exact here | exact arg

  obtain ⟨b,k,J,next,run,post,kept,ext,held,top,hd,size⟩ := packed initial left out
  let file:=Store.extra (R:=18) (K:=19) (prepared s)
  let u:= b.extend file
  have bank := (Lift.program program).bank_runs file run
  unfold small file at bank
  rw [Store.extend_base] at bank
  have end_ : restore.exec u=some (restored u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (restore.sound 0 end_).1)
  have time : prepare.cost+restore.cost≤60 := by decide
  have sz : b.size=s.size := size
  refine ⟨restored u,k,J,next,full_.mono (by omega) ?_,
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,ext,?_,held,top.trans root,hd,size⟩
  · change max s.size (max s.size b.size)≤s.size;omega
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
