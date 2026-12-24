module

public import DCH.Hull.ChartSlotGroveDeferredProgram
public import DCH.Hull.ChartSlotArchiveLogProgram
public import DCH.Hull.ChartSlotGroveCleanPrice
public import DCH.Hull.ChartSlotGroveCleanRows
import Mathlib.Tactic

/-! Logged calls produce the same frame and billing receipts as plain erasures. -/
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

namespace Logged
variable (run : Logged hs ranks d node p L s H X l t J r b bs)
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

end Logged
theorem Logged.limits (run : Logged hs ranks d node p L s H X l t J r b bs)
    (cap : l.weight≤n) : Limited b bs n := by
  obtain ⟨_,_,first,rest,_⟩ := run.trace
  have depth : ∀q∈b::bs,2^q.sets.length≤n := fun q h => (run.depths q h).le.trans cap
  have size : l.lines.card≤n := l.fit.trans cap
  obtain ⟨amount,rows⟩ := first.limits (depth b List.mem_cons_self) (by rw [run.input];exact size)
  obtain ⟨cost,room⟩ := rest.limits (fun q h => depth _ (List.mem_cons_of_mem _ h))
    ((Finset.card_le_card (Finset.erase_subset ..)).trans size)
  simp only [Limited,List.map_cons,List.sum_cons,Nat.succ_mul]
  omega

open Prepare.Operand.Index (same_cells)
theorem Logged.arrival (go : Logged hs m.keys d node p L s H X l t J r b bs)
    (prior : Thread H node X) : Arrival m d p H node (l.lines ∩ L) s t J := by
  obtain ⟨_,_,first,rest,ext,_⟩ := go.trace
  obtain ⟨_,_,_,_,delivery,_⟩ := first.issued
  refine ⟨go.output,go.saved,?_,?_,?_,?_⟩
  · intro q h
    obtain ⟨a,c⟩ := rest.read (delivery.stable h)
    exact ⟨Merger.Physical.SourceSplice.Extends.read ext a,
      Merger.Physical.SourceSplice.Extends.read ext c⟩
  · exact fun h => (rest.over (delivery.over h)).more ext
  · intro i hi
    exact JoinDelete.Physical.JoinFork.extends_mem ext (rest.keys (delivery.keys hi))
  · obtain ⟨Y,forest,kept⟩ := go.covered
    intro A start B stop y hy ne
    rw [←same_cells prior start] at hy
    rw [←same_cells forest.current.thread stop]
    exact kept y hy ne

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
