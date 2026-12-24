module

public import DCH.Hull.ChartSlotArchiveLogLoop
public import DCH.Hull.ChartSlotGroveDeferredSweep
import Mathlib.Tactic

/-! The guarded interval produces both an ordered live packet and a physical log of removed keys. -/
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

def loggedSweep : RecordCode :=
  .seq 0 ((beginSweep.code 0).bank 1) (.seq 0 recordedLoop ((endSweep.code 0).bank 1))

structure LoggedSweep (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (frame : Rows 6) (L : Finset Point)
    (p : Point) (X : List Cell) (S : Finset Point) (s : Machine)
    (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ) (r : Block rep) (t : Machine)
    (J : Rows 9) (k : Rows 6) (next : ℕ → ℕ) (bs : List Bill) : Prop where
  run : ∃w,loggedSweep.Runs (ledger s .nil) (ledger t w) (bill (S ∩ L) p bs+34*bs.length)
    (s.size+extra bs+bs.length) ∧ ProtectedLog J k next w (bs.map Bill.point).reverse
  hands : Safe s t
  kept : Kept H m mate J k next
  log : History hs ranks d node L H J (S.erase p) r.lines bs
  present : Present r
  covered : ∃Z,Family hs ranks ∅ d J r node Z ∧ ∀x∈X,x.point≠p → x∈Z
  clean : UpperChain r.lines=UpperChain ((S ∩ L).erase p)
  balance : (packet (S ∩ L) p).length+bs.length=
    (packet S p).length+(bs.map Bill.reply).sum
  ok : Descent.Ready t J next k frame
  closed : Lift.Closed J
  output : Window d p (S ∩ L) node (Upward.output t J)
  nil_ : t.reg 8=.nil
  depths : ∀q∈bs,2^q.sets.length=r.weight

set_option maxHeartbeats 750000 in
set_option maxRecDepth 4096 in
theorem loggedSweep_runs {Z : List Cell} (before : At d H S node X) (same : UpperChain S=UpperChain (S ∩ L))
    (win : Window d p S node (Upward.output s J)) (zero : s.reg 8=.nil)
    (now : Family hs ranks ∅ d J l node Z) (high : 1<l.weight) (present : Present l) (eq : l.lines=S.erase p)
    (survive : ∀x∈X,x.point≠p → x∈Z)
    (ok : Descent.Ready s J mate m frame) (closed : Lift.Closed J)
    (flags : Flags d J mate m frame L l.lines) :
    ∃t K k next bs,∃r : Block rep,r.weight=l.weight ∧
      LoggedSweep hs ranks d node frame L p X S s J m mate r t K k next bs := by
  obtain ⟨A,R,B,u,init,initSize,safe,cells,ordered,start⟩ := beginSweep_runs win zero now high ok closed flags
  subst Z
  have current : At d J (S.erase p) node (A++R++B) := eq ▸ now.current
  have cut := edges before current ordered survive
  obtain ⟨v,K,k,next,Y,bs,w,r,walk,saved_,mid,kept,log,mass,has_,depths,balance,post⟩ := start.ledger_loop (w:=.nil) (ps:=[]) present rfl
  rw [eq] at log
  have top : At d K r.lines node (A++Y++B) := post.family.current
  have fresh := cut.exact before top log.tally.1
  have meeting := log.tally.2.1
  have inter : r.lines ∩ L=(S ∩ L).erase p := by
    rw [meeting];ext q;simp only [Finset.mem_inter,Finset.mem_erase];tauto
  have clean := (cut.live top same post.seen).trans (congrArg UpperChain inter)
  have answer : Y.map Cell.point=packet (S ∩ L) p := by
    rw [fresh]
    unfold packet JoinDelete.ReplyPath.reply JoinDelete.newlyVisible
    rw [clean,same]
  obtain ⟨t,finish_,_,held,ready,report,clear⟩ := post.endSweep_runs clean answer
  have total := Routine.seq_runs 0 ((beginSweep.code 0).bank_runs (fun _ : Fin 1 => .nil) init)
    (Routine.seq_runs 0 walk ((endSweep.code 0).bank_runs (fun _ : Fin 1 => w) finish_))
  have length : (packet (S ∩ L) p).length=Y.length := by rw [←answer,List.length_map]
  refine ⟨t,K,k,next,bs,r,mass,⟨w,total.mono ?_ ?_,by simpa only [List.append_nil] using saved_⟩,safe.trans (mid.trans held),kept,log,has_,
    ⟨_,post.family,?_⟩,clean,?_,ready,post.closed,report,clear,fun q h => (depths q h).trans mass.symm⟩
  · rw [bill,length,cost];omega
  · have bound : v.size≤u.size+extra bs+bs.length := walk.output_size
    omega
  · intro x hx ne
    change x∈A++Y++B
    have h := cut.keep x hx ne
    simp only [List.mem_append] at h ⊢;tauto
  rw [length,←ordered,List.length_map];exact balance

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
