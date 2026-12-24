module

public import DCH.Hull.ChartSlotPeelAnswerLink
import Mathlib.Tactic

/-! An extra register retains the original packet across the strong density branch and survivor extraction. -/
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

abbrev retain (s : Machine) (w : Word) := s.extend (fun _ : Fin 1 => w)
def save : Script 38 6 := assign (.copy 2 37)
def erase : Routine 38 6 := .seq 0 (report.bank 1) (.seq 0 (save.code 0) (Check.gate.bank 1))

theorem save_runs (t : Machine) (w : Word) :
    (save.code 0).Runs (retain t w) (retain t (t.reg 2)) 1 t.size := by
  have eq : (retain t w).put 37 (t.reg 2)=retain t (t.reg 2) := by
    unfold retain Store.extend Store.put
    rw [PointerMachine.Store.mk.injEq]
    exact ⟨by funext i;fin_cases i <;> rfl,rfl⟩
  have step : save.exec (retain t w)=some (retain t (t.reg 2)) := by
    change some ((retain t w).put 37 (t.reg 2))=_
    rw [eq]
  exact (save.sound 0 step).1

open Upward (reports)
theorem erase_runs (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) (sep : Disjoint r.lines l.lines)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H)

    (hx : x∈X) (pt : x.point=p)
    (arg : s.reg 0=.ptr (d.base p)) (slot_ : s.reg 2=.ptr x.addr)
    (live : (l.lines.erase p).Nonempty) (w : Word) :
    let z := ((BlockState.primary hs).erase l p).ret
    ∃t J n xs work A v F k next u K area last Y owner bs,
      roundPacket.Runs s t work (s.size+14*reports p xs+2*(packet l.lines p).length) ∧
      Shipment hs ranks d p H node x l.lines n s t J xs work ∧

      report.Runs s v (work+126*(packet l.lines p).length+203)
        (s.size+14*reports p xs+2*(packet l.lines p).length) ∧
      2^xs.length=l.weight ∧ z.lines=l.lines.erase p ∧ z.weight=l.weight ∧
      (∀y∈X,y.point≠p → y∈A) ∧
      Mint.Tree hs ranks d F z node A ∧ Mint.Tree hs ranks d F r i B ∧
      Check.Completed hs ranks d node i frame z r A B v F k next u K area last Y owner bs ∧
      Kept H m mate K area last ∧
      erase.Runs (retain s w) (retain u (t.reg 2))
        (work+126*(packet l.lines p).length+time A bs+228)
        (s.size+14*reports p xs+2*(packet l.lines p).length+peak A bs) ∧
      Held d K (packet l.lines p) ((retain u (t.reg 2)).reg 37) := by
  obtain ⟨t,J,n,xs,work,A,v,F,k,next,run,delivery,first,kept,ready,closed_,post,other,ids,
    weight,high,dis,remains,reply,root,same,depth⟩ :=
    report_runs tree third sep joined ok closed hx pt arg slot_
  obtain ⟨u,K,area,last,Y,owner,bs,done_⟩ :=
    Check.refresh post other dis high ready closed_ root (ids.symm ▸ live)
  refine ⟨t,J,n,xs,work,A,v,F,k,next,u,K,area,last,Y,owner,bs,
    run,delivery,first,depth,ids,weight,remains,post,other,done_,?_⟩
  obtain ⟨_,_,_,_,prepared,exec,_⟩ := done_

  have saved := save_runs v w
  rw [same] at saved reply
  have a := report.bank_runs (fun _ : Fin 1 => w) first
  have b := Check.gate.bank_runs (fun _ : Fin 1 => t.reg 2) exec
  have bound := first.output_size
  exact ⟨kept.trans prepared.kept,
    (Routine.seq_runs 0 a (Routine.seq_runs 0 saved b)).mono (by omega) (by omega),
    reply.after prepared⟩
end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
