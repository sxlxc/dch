module

public import DCH.Hull.ChartSlotCompanionKept
import Mathlib.Tactic

/-! Both chart hulls and the child's previous heap survive reclamation of the upper cache. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

def Owners (H : Rows 9) (d : JoinDelete.Physical.Directory) (leaf : ℕ) (S : Finset Point) :=
  ∀p∈S,∃row,H.lookup (d.base p)=some row ∧ row 2≠.ptr leaf

include q in
theorem owners (closed : Lift.Closed H)
    (bases : ∀p∈S∪T,d.base p∈H.keys) : Owners H d leaf (S∪T) := by
  intro p hp
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (bases _ hp)
  exact ⟨r,rd,fun e => q.fresh_ _ (q.header (by simp)) (closed _ _ rd _ _ e)⟩

theorem kept_base (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))
    {X : List Cell} (hull : JoinVisibility.HullList d K (S∪T) X) (hc : c∈X) :
    ∃row,(q.kept m).lookup c.base=some row ∧ row 0=.scalar c.point.1 ∧ row 1=.scalar c.point.2 ∧
      row 2≠.ptr leaf := by
  have hit : c.point∈S∪T :=
    upperVertices_subset _ (mem_upperChain.mp (hull.points ▸ List.mem_map_of_mem hc))
  obtain ⟨r,rd,off⟩ := own _ hit
  rw [←hull.handles _ hc] at rd
  obtain ⟨v,lk,x,y⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload hull.chain hc).2
  cases Option.some.inj ((q.extends_ _ _ rd).symm.trans lk)
  exact ⟨r,q.kept_old ext _ _ rd,x,y,off⟩

theorem kept_thread (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))
    {node : ℕ} {X : List Cell} (th : Thread K node X)
    (hull : JoinVisibility.HullList d K (S∪T) X) (outside : node∉q.gone)
    (apart : ∀i∈X.map Cell.addr,i∉q.gone) : Thread (q.kept m) node X := by
  have same (i) (ok : i∈node::X.map Cell.addr) (f : Fin 9) (ne : f=0 ∨ f=1 ∨ f=8) :
      FingerTree.Code.read (q.kept m) i f=FingerTree.Code.read K i f := by
    have off := (List.mem_cons.mp ok).elim (fun e => e.symm ▸ outside) (apart _)
    have mem : i∈K.keys := by
      rcases List.mem_cons.mp ok with rfl|inside
      · obtain ⟨v,rd,_⟩ := Option.map_eq_some_iff.mp th.forward.1
        exact Finmap.mem_of_lookup_eq_some rd
      exact th.cells.live _ inside
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
    rw [q.kept_read ext off]
    rcases ne with rfl|rfl|rfl <;> simp [FingerTree.Code.read,ext _ _ rd,rd]
  have f := th.forward.copy (fun i h => same _ h 1 (by decide))
  refine ⟨f,th.backward.copy (fun i h => same _ (by simpa using h) 8 (by decide)),
    th.unique,Merger.Physical.SourceSplice.build_chain _ f.2 ?_⟩
  intro c hc
  obtain ⟨r,rd,x,y,_⟩ := q.kept_base ext own hull hc
  exact ⟨(same _ (.tail _ (List.mem_map_of_mem hc)) 0 (by decide)).trans
    (Merger.Physical.SourceSplice.Chain.hasPayload hull.chain hc).1,r,rd,x,y⟩

theorem kept_upper (ext : Extends K m.heap) (own : Owners H d leaf (S∪T)) :
    Thread (q.kept m) root q.fork.upper :=
  q.kept_thread ext own q.parent.level q.currentImage.upperHull q.parent_off (by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    exact q.upper_off hc)

theorem kept_view (ext : Extends K m.heap) (own : Owners H d leaf (S∪T)) :
    ExtractorMove.View (q.kept m) q.fork.upper ∅ leaf := by
  refine ⟨(q.kept_upper ext own).cells,?_⟩
  intro c hc
  obtain ⟨r,rd,_,_,off⟩ := q.kept_base ext own q.currentImage.upperHull hc
  exact ⟨r,rd,by simp [off]⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
