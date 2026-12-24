module

public import DCH.Hull.ChartSlotPeelSealBuild
import Mathlib.Tactic

/-! Execute the tape and its header on the 37-register primary chart. -/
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

open JoinLevel (allocated alloc alloc_runs blank rootOf)
open Merger.Physical.SourceSplice (nextAt Links)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem}
namespace Seal

open Lift (moved renamed_read)
variable {g : Names} {h h' : Lift.Host 16}

variable {leaf : ℕ}
theorem packed (initial : Lift.Start h m frame H mate) (th : Thread H node X)
    (root : h.reg 4=.ptr node) :
    ∃h' k J next Y leaf,(Lift.program program).Runs h h' (259*X.length+630) h'.size ∧
      Lift.Start h' k frame J next ∧ Kept H m mate J k next ∧ Extends H J ∧
      Copy J X Y ∧ h'.reg 1=head Y ∧ h'.reg 4=.ptr node ∧ h'.size=h.size+2*(X.length+1) ∧
      Book J leaf Y ∧ h'.reg 13=.ptr leaf ∧ (∀i∈Y.map Cell.addr,i∉H.keys) := by

  obtain ⟨dst,Y,leaf,go,copy,size,tape,book,pos,top,addr,fresh⟩ := runs (a:=Lift.window h H) th root
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have ext := Lift.retained post.image copy initial.ready.1 post.held
  have stable (x : Cell) (hx : x∈X) : g x.addr=x.addr ∧ g x.base=x.base := by
    obtain ⟨u,v⟩ := Chain.hasPayload th.cells hx
    exact ⟨post.held _ (read_live u),post.held _ (Finmap.mem_of_lookup_eq_some v.choose_spec.1)⟩
  have total := post.size
  have actual : b.size=h.size+2*(X.length+1) := by omega
  refine ⟨b,k,J,next,Y.map (moved g),g leaf,run.mono (by omega) (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,ext,
    Tape.rename tape post.image stable,?_,?_,actual,book.rename post.image,?_,?_⟩
  · change b.reg (Lift.reg 1)=_
    rw [post.heap.ports,HeapFrame.row_apply,pos]
    cases Y <;> rfl
  · change b.reg (Lift.reg 4)=_
    rw [post.heap.ports,HeapFrame.row_apply,top,HeapFrame.word,post.held _ (read_live th.forward.1)]

  · change b.reg (Lift.reg 13)=_
    rw [post.heap.ports,HeapFrame.row_apply,addr];rfl
  intro i hi old
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  change g x.addr∈H.keys at old
  have eq := g.injective (post.held _ old)
  exact fresh _ (List.mem_map_of_mem hx) (eq ▸ old)

open SingletonEdit (small)
open Upward (restore restored)

def prepare : Fragment := .seq (ops [.assignment (.clear 0),.assignment (.clear 1),
  .assignment (.clear 8)]) loadCaller
def prepared (s : Machine) := loadedCaller (((s.put 0 .nil).put 1 .nil).put 8 .nil)
def keep : Fragment := .seq (ops [.assignment (.copy 1 0),.assignment (.copy 13 36)]) restore
def returned (s : Machine) := restored ((s.put 0 (s.reg 1)).put 36 (s.reg 13))

def call : Descent.Program :=
  .seq 0 (prepare.code 0) (.seq 0 ((Lift.program program).bank 19) (keep.code 0))

set_option maxRecDepth 4096 in
theorem call_runs (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (th : Thread H node X) (root : s.reg 4=.ptr node) :
    ∃t k J next Y leaf,call.Runs s t (259*X.length+695) t.size ∧
      Descent.Ready t J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Cleanup.Safe s t ∧ Copy J X Y ∧ Book J leaf Y ∧
      t.reg 0=head Y ∧ t.reg 4=.ptr node ∧ t.reg 36=.ptr leaf ∧
      t.size=s.size+2*(X.length+1) ∧ (∀i∈Y.map Cell.addr,i∉H.keys) := by
  have ev : prepare.exec s=some (prepared s) := rfl
  have init : (prepare.code 0).Runs s (prepared s) prepare.cost s.size := (prepare.sound 0 ev).1
  have initial : Lift.Start (small (prepared s)) m frame H mate := by
    have no : Lift.Live H .nil := by intro _ eq;cases eq

    have here : Lift.Live H (s.reg 4) := by
      rw [root];intro i eq;cases Word.ptr.inj eq;exact read_live th.forward.1
    refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
    intro i;fin_cases i <;> first | exact no | exact here
  obtain ⟨b,k,J,next,Y,leaf,run,post,kept,ext,tape,hd,hdr,size,book,addr,fresh⟩ :=
    packed initial th root
  let bank_ := Store.extra (R:=18) (K:=19) (prepared s)
  let u := b.extend bank_
  have bank := (Lift.program program).bank_runs bank_ run
  unfold small bank_ at bank
  rw [Store.extend_base] at bank
  have end_ : keep.exec u=some (returned u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (keep.sound 0 end_).1)
  have time : keep.cost+prepare.cost≤62 := by decide
  have le : s.size≤b.size := run.input_size
  refine ⟨returned u,k,J,next,Y,leaf,full_.mono (by omega) ?_,
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,ext,?_,tape,book,hd,hdr,addr,size,fresh⟩
  · change max s.size (max b.size b.size)≤b.size;omega
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

end Seal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
