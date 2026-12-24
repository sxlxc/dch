module

public import DCH.Hull.ChartSlotGroveDeferredProgram
import Mathlib.Tactic

/-! The execution log bounds the loop by its charged merger descents and the returned report. All other blocks survive at their original addresses. -/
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

open Merger.Physical (Extends)
open Upward (External)
variable {b : Bill} {bs : List Bill}

namespace Fulfilled
variable (run : Fulfilled hs ranks d node p L s H X l t J r b bs)
include run

theorem invoice :
    time (packet (l.lines ∩ L) p) b bs+((b::bs).map Bill.reserve).sum ≤
    ((b::bs).map Bill.credit).sum+88*(packet (l.lines ∩ L) p).length+298 := by
  obtain ⟨_,_,first,rest,_⟩ := run.trace
  have one := first.cost
  have tail := rest.invoice
  rw [Bill.charge] at one
  simp only [time,List.map_cons,List.sum_cons]
  omega

theorem tally :
    r.lines⊆l.lines.erase p ∧
    r.lines ∩ L=(l.lines ∩ L).erase p ∧
    (r.lines \ L).card+bs.length=(l.lines.erase p \ L).card := by
  obtain ⟨_,_,_,rest,_⟩ := run.trace
  obtain ⟨sub,eq,num⟩ := rest.tally
  exact ⟨sub,eq.trans (by ext;simp only [Finset.mem_inter,Finset.mem_erase];tauto),num⟩

theorem other (tree : Family hs ranks ∅ d H out i A) (dis : Disjoint out.lines l.lines) :
    Family hs ranks ∅ d J out i A := by
  obtain ⟨_,_,first,rest,ext,_⟩ := run.trace
  obtain ⟨_,_,_,_,delivery,_⟩ := first.issued
  have apart : Disjoint out.lines b.source := by rw [run.input];exact dis
  exact (rest.other (delivery.other_family tree apart)
    (dis.mono_right (Finset.erase_subset ..))).extend ext

theorem report : ∃U,Extends U J ∧ External d U J (packet (l.lines ∩ L) p) (t.reg 2) := by
  obtain ⟨_,U,_,_,ext,res⟩ := run.trace
  exact ⟨U,ext,res⟩

theorem after :
    ∃Y,At d J ((l.lines ∩ L).erase p) node Y ∧ ∀x∈X,x.point≠p → x∈Y := by
  obtain ⟨Y,tree,remain⟩ := run.covered
  have now := tree.current
  exact ⟨Y,⟨now.thread,⟨now.hull.chain,now.hull.points.trans run.clean,now.hull.handles⟩,
    now.count,now.vertical⟩,remain⟩

end Fulfilled

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
