module

public import DCH.Hull.ChartSlotGroveDeferredReload
import Mathlib.Tactic

/-! The guarded loop fits the same caller as one root merger operation. Its extra live memory is a single temporary row plus the storage of the recursive erasures. -/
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

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
theorem guarded_runs {Z : List Cell} (before : At d H S node X)
    (same : UpperChain S=UpperChain (S ∩ L))
    (win : Window d p S node (Upward.output s J)) (zero : s.reg 8=.nil)
    (now : Family hs ranks ∅ d J l node Z) (high : 1<l.weight) (present : Present l)
    (eq : l.lines=S.erase p) (survive : ∀x∈X,x.point≠p → x∈Z)
    (ok : Descent.Ready s J mate m frame) (closed : Lift.Closed J)
    (flags : Flags d J mate m frame L l.lines) :
    ∃t K k next bs,∃r : Block rep,
      guardedSweep.Runs s t (bill (S ∩ L) p bs+30) (s.size+extra bs+1) ∧
      Descent.Ready t K next k frame ∧ Hands s t ∧
      Window d p (S ∩ L) node (Upward.output t K) ∧ t.reg 8=.nil ∧
      r.weight=l.weight ∧
      ∃i v,Swept hs ranks d node (frame.insert i (saved s)) L p X S
        (suspend s i) J m mate r v K k next bs := by
  obtain ⟨i,off,init,sz⟩ := save_runs s
  obtain ⟨ready,marks,free⟩ := hold ok flags off
  have pointed : Window d p S node (Upward.output (suspend s i) J) := ⟨win.header,win.stored⟩
  obtain ⟨v,K,k,next,bs,r,mass,all_⟩ := sweep_runs before same pointed zero
    now high present eq survive ready closed marks
  obtain ⟨t,final_,ok_,hands,out,clear⟩ := restore_runs free all_.hands all_.ok all_.output all_.nil_
  have total := Routine.seq_runs 0 init (Routine.seq_runs 0 all_.run final_)
  have limit := all_.run.output_size
  exact ⟨t,K,k,next,bs,r,total.mono (by omega) (by omega),ok_,hands,out,clear,
    mass,i,v,all_⟩

theorem pass {a b c : Machine} (ab : Hands a b) (bc : Hands b c) : Hands a c :=
  fun i hi => (bc i hi).trans (ab i hi)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
