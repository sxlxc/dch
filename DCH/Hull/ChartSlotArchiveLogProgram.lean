module

public import DCH.Hull.ChartSlotArchiveLogGuard
public import DCH.Hull.ChartSlotGroveDeferredProgram
import Mathlib.Tactic

/-! Visible deletion with a reclamation log. Ledger register 37 is initially null. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {bs : List Bill}

open Merger.Physical (Extends)
open Upward (send External)

def logged : RecordCode := .seq 0 (roundPacket.bank 1) (.seq 0 loggedGuard (send.bank 1))

structure Logged (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (p : Point) (L : Finset Point)
    (s : Machine) (H : Rows 9) (X : List Cell) (l : Block rep)
    (t : Machine) (J : Rows 9) (r : Block rep) (b : Bill) (bs : List Bill) : Prop where
  point : b.point=p
  depths : ∀q∈b::bs,2^q.sets.length=l.weight
  input : b.source=l.lines
  trace : ∃K U,Issued hs ranks d node H K b ∧
    History hs ranks d node L K U (l.lines.erase p) r.lines bs ∧
    Extends U J ∧ External d U J (packet (l.lines ∩ L) p) (t.reg 2)
  output : Window d p (l.lines ∩ L) node (Upward.output t J)
  clear : t.reg 8=.nil
  saved : Hands s t
  weight : r.weight=l.weight
  present : Present r
  covered : ∃Y,Family hs ranks ∅ d J r node Y ∧
    ∀x∈X,x.point≠p → x∈Y
  clean : UpperChain r.lines=UpperChain ((l.lines ∩ L).erase p)
  balance : (packet (l.lines ∩ L) p).length+bs.length=
    (packet l.lines p).length+(bs.map Bill.reply).sum

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem logged_runs (tree : Family hs ranks ∅ d H l node X)
    (high : 1<l.weight) (hx : x∈X) (pt : x.point=p)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (arg : s.reg 0=.ptr (d.base p)) (slot : s.reg 2=.ptr x.addr)
    (same : UpperChain l.lines=UpperChain (l.lines ∩ L))
    (flags : Flags d H mate m frame L (l.lines.erase p)) :
    ∃u J k next r b bs a_,
      logged.Runs (ledger s .nil) (ledger u a_) (time (packet (l.lines ∩ L) p) b bs+34*bs.length)
        (s.size+space (packet (l.lines ∩ L) p) b bs+bs.length) ∧
      ProtectedLog J k next a_ (bs.map Bill.point).reverse ∧ Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧
      Lift.Closed J ∧ Logged hs ranks d node p L s H X l u J r b bs := by
  obtain ⟨n,t,w,K,a,xs,work,Y,run,ready,held,cl,receipt,post,joined,remain,_,_,_,depth,_⟩ :=
    Prepare.Operand.Index.nested_runs tree high hx pt ok closed arg slot
  let edited := ((BlockState.primary hs).erase l p).ret
  have hit : p∈l.lines := upperVertices_subset _ (mem_upperChain.mp
    (tree.current.hull.points ▸ List.mem_map.mpr ⟨x,hx,pt⟩))
  have ids : edited.lines=l.lines.erase p := (BlockState.primary hs).erase_set _ _ hit
  obtain ⟨_,_,_,_,_,_,_,there,_⟩ := Outer.erasure_report hs l p hit
  have marks : Flags d K a w frame L edited.lines := by rw [ids];exact flags.keep held (Finset.Subset.refl _)
  obtain ⟨v,U,z,g,bs,r,scan,ok_,save_,win,nil_,mass,i,mid,cured⟩ :=
    loggedGuard_runs tree.current same receipt.output receipt.clear post joined
      ⟨_,there⟩ ids remain ready cl marks
  obtain ⟨u,k,J,next,finish_,active,kept,no,report,zero,hands,ext,out,length⟩ :=
    Upward.send_runs ok_ cured.closed win nil_
  let b : Bill := ⟨p,l.lines,xs,work⟩
  have ran : roundPacket.Runs s t work (s.size+b.space) := by
    change roundPacket.Runs s t work
      (s.size+14*Upward.reports p xs+2*(JoinDelete.newlyVisible l.lines edited.lines).length)
      at run
    rw [ids,Nat.add_assoc] at run
    exact run
  obtain ⟨a_,walk,logs⟩ := scan
  have total := Routine.seq_runs 0 (roundPacket.bank_runs (fun _ : Fin 1 => .nil) ran)
    (Routine.seq_runs 0 walk (send.bank_runs (fun _ : Fin 1 => a_) finish_))
  have size := ran.output_size
  have peak : v.size≤t.size+extra bs+1+bs.length := walk.output_size
  obtain ⟨Z,family,survive⟩ := cured.covered
  refine ⟨u,J,k,next,r,b,bs,a_,total.mono ?_ ?_,logs.kept kept,active,held.trans (cured.kept.trans kept),no,rfl,?_,rfl,
    ⟨K,U,⟨x,n,s,t,receipt,ran,pt,arg,slot⟩,cured.log,ext,out⟩,
    report,zero,pass receipt.saved (pass save_ hands),mass.trans
      (BlockState.eraseCall hs _ _).property.weight,cured.present,⟨Z,family.extend ext,survive⟩,
    cured.clean,cured.balance⟩
  · simp only [bill,time,b]
    omega
  · rw [space];omega
  · intro q h
    rcases List.mem_cons.mp h with rfl|h
    · exact depth
    exact (cured.depths q h).trans (mass.trans (BlockState.eraseCall hs _ _).property.weight)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
