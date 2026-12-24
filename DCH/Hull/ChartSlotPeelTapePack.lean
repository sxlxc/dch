module

public import DCH.Hull.ChartSlotPeelTapeLoop
import Mathlib.Tactic

/-! Pack the native tape on the chart and retain the original handles. -/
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
namespace Tape

open Lift (moved renamed_read)
variable {g : Names} {h h' : Lift.Host 16}

theorem rename (copy : Copy H X Y) (emb : Embeds g ∅ H J)
    (hold : ∀x∈X,g x.addr=x.addr ∧ g x.base=x.base) :
    Copy J X (Y.map (moved g)) := by
  induction copy with
  | nil => exact .nil
  | @cons x y X Y row edge tail_ base _ ih =>
    obtain ⟨addr,baseeq⟩ := hold x List.mem_cons_self
    obtain ⟨v,rd,a,b⟩ := base
    have ref := renamed_read emb row.ref
    rw [HeapFrame.word,addr] at ref
    refine .cons ⟨row.point,?_,renamed_read emb row.guard_,ref⟩ (renamed_read emb edge) ?_
      ⟨_,emb.localRow _ _ rd,?_,?_⟩ (ih (fun z hz => hold z (.tail _ hz)))
    · change g y.base=x.base
      rw [row.base,baseeq]
    · cases Y <;> exact renamed_read emb tail_
    · rw [row_apply,a];rfl
    rw [row_apply,b];rfl

theorem packed (initial : Lift.Start h m frame H mate) (th : Thread H node X)
    (root : h.reg 4=.ptr node) :
    ∃h' k J next Y,(Lift.program program).Runs h h' (210*X.length+168) h'.size ∧
      Lift.Start h' k frame J next ∧ Kept H m mate J k next ∧ Extends H J ∧
      Copy J X Y ∧ h'.reg 1=head Y ∧ h'.reg 4=.ptr node ∧ h'.size=h.size+2*X.length := by

  obtain ⟨dst,Y,go,copy,size,_,tape,pos,top⟩ := runs (a:=Lift.window h H) th root
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have ext := Lift.retained post.image copy initial.ready.1 post.held
  have stable (x : Cell) (hx : x∈X) : g x.addr=x.addr ∧ g x.base=x.base := by
    obtain ⟨u,v⟩ := Chain.hasPayload th.cells hx
    exact ⟨post.held _ (read_live u),post.held _ (Finmap.mem_of_lookup_eq_some v.choose_spec.1)⟩
  have total := post.size
  have actual : b.size=h.size+2*X.length := by omega
  refine ⟨b,k,J,next,Y.map (moved g),run.mono (by omega) (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,ext,
    rename tape post.image stable,?_,?_,actual⟩
  · change b.reg (Lift.reg 1)=_
    rw [post.heap.ports,HeapFrame.row_apply,pos]
    cases Y <;> rfl
  change b.reg (Lift.reg 4)=_
  rw [post.heap.ports,HeapFrame.row_apply,top,HeapFrame.word,post.held _ (read_live th.forward.1)]

end Tape

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
