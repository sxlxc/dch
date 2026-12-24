module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowOne
import Mathlib.Tactic

/-! Charge every tag write and preserve the other five fields in every owner. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

/-- A marker pass may change field 3 only, and only in touched rows. -/
structure Change (book next : Rows 6) (keys : List ℕ) : Prop where
  same : next.keys=book.keys
  outside : ∀i∉keys,next.lookup i=book.lookup i
  keep : ∀i row,book.lookup i=some row →
    ∃v,next.lookup i=some v ∧ ∀f : Fin 6,f≠3 → v f=row f

theorem Mark.change (done_ : Mark g ps tag book next) :
    Change book next (ps.map g) := by
  refine ⟨done_.keys,fun i hi => (done_.rows i).trans (ite_eq_right hi),?_⟩
  intro i row rd
  rw [done_.rows,rd]
  split
  · exact ⟨_,rfl,fun _ ne => Function.update_of_ne ne ..⟩
  exact ⟨_,rfl,fun _ _ => rfl⟩

theorem Change.trans {a b : List ℕ} (first : Change book next a) (second : Change next after b) :
    Change book after (a++b) := by
  refine ⟨second.same.trans first.same,?_,?_⟩
  · intro i off
    simp only [List.mem_append,not_or] at off
    exact (second.outside _ off.2).trans (first.outside _ off.1)
  intro i row rd
  obtain ⟨u,hit,saved⟩ := first.keep _ _ rd
  obtain ⟨v,post,held⟩ := second.keep _ _ hit
  exact ⟨_,post,fun f ne => (held f ne).trans (saved f ne)⟩

theorem Mark.labelled (done_ : Mark g piece.points.reverse (.ptr (g piece.last)) book next)
    (live : ∀p∈piece.points,g p∈book) : Labelled g next piece := by
  refine ⟨?_⟩
  intro p hp
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (live p hp)
  rw [done_.rows,ite_eq_left (List.mem_map_of_mem (List.mem_reverse.mpr hp)),rd]
  exact ⟨_,rfl,rfl⟩

def write : Code37 := .repeatWhile test 0 writeOne

theorem write_runs (ok : Layout book w frame s) (on_ : Guard s)
    (src : Reports c w (s.reg 0) pieces_)
    (live : ∀p∈pieces_.flatMap Piece.points,Origin c g frame p ∧ g p∈book)
    (uniq : ((pieces_.flatMap Piece.points).map g).Nodup) :
    ∃t k,write.Runs s t (13*lineCount pieces_+22*pieces_.length+1) s.size ∧
      Layout k w frame t ∧ Change book k ((pieces_.flatMap Piece.points).map g) ∧
      (∀piece∈pieces_,Labelled g k piece) ∧ saved s t := by
  induction pieces_ generalizing s book with
  | nil =>
    have stop : test.target s=some false := by rw [on_.2,show s.reg 0=.nil from src];rfl
    exact ⟨s,book,Routine.while_done stop,ok,⟨rfl,fun _ _ => rfl,fun _ _ rd => ⟨_,rd,fun _ _ => rfl⟩⟩,
      by simp,fun _ _ _ => rfl⟩
  | cons a as ih =>
    have go : test.target s=some true := by
      obtain ⟨_,_,ptr,_⟩ := src
      rw [on_.2,ptr];rfl
    rw [List.flatMap_cons] at live
    rw [List.flatMap_cons,List.map_append,List.nodup_append] at uniq
    have here := fun p hp => live p (List.mem_append_left _ hp)
    obtain ⟨v,y,run,mid,edit,rest,guard_,safe⟩ := writeOne_runs ok on_ src here
    obtain ⟨t,k,loop,out,more,labels,kept⟩ := ih mid guard_ rest (by
      intro p hp
      obtain ⟨addr,mem⟩ := live p (List.mem_append_right _ hp)
      exact ⟨addr,show g p∈y.keys by rw [edit.keys];exact mem⟩) uniq.2.1
    have full := Routine.while_step (reg:=0) go run loop
    have size := run.output_size
    simp only [lineCount,List.flatMap_cons,List.map_append,List.length_append,List.length_cons] at loop full ⊢
    refine ⟨t,k,full.mono (by omega) (by omega),out,?_,?_,fun i lo ne =>
      (kept i lo ne).trans (safe i lo ne)⟩
    · have changed : Change book y (a.points.map g) := by
        have ch := edit.change
        rw [List.map_reverse] at ch
        exact ⟨ch.same,fun i off => ch.outside i (by simpa using off),ch.keep⟩
      exact changed.trans more
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hit
    · refine ⟨?_⟩
      intro p hp
      rw [more.outside (g p) (fun m => uniq.2.2 (g p) (List.mem_map_of_mem hp) (g p) m rfl)]
      exact (edit.labelled (fun q h => (here q h).2)).label _ hp
    exact labels b hit

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
