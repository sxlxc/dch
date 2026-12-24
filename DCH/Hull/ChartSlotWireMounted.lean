module

public import DCH.Hull.ChartSlotWireImageIssued
import Mathlib.Tactic

/-! Separate historical creation from the current frame of a joined pair of mergers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


/-- Rows allocated by the joined object. Its caller's point records are shared. -/
def Wired.ownedRows (q : Wired H K d S T A B l r child leaf root) :=
  [root,child,leaf]++(q.fork.lowerCache.rows++q.fork.upperCache.rows)++
    (q.fork.lower++q.fork.upper).map Cell.addr

theorem Wired.owned_fresh (q : Wired H K d S T A B l r child leaf root) :
    ∀i∈q.ownedRows,i∉H.keys := by
  intro i hi
  simp only [ownedRows,List.mem_append,List.map_append] at hi
  rcases hi with (header|cache)|occ
  · exact q.fork.ownsNodes.2 i header
  · exact cache.elim q.fork.lowerCache.rows_fresh q.fork.upperCache.rows_fresh
  · exact occ.elim q.fork.lowerCache.output_fresh q.fork.upperCache.output_fresh

/-- The physical Create calls supply the initial image. Only the joined rows,
their coordinate bases and locator links are required at a later call. The
caller may publish the new root into an old slot before invoking Replace. -/
structure Mounted (H K : Rows 9) (d : JoinDelete.Physical.Directory) (S T : Finset Point)
    (A B : List Vertex) (l r child leaf root : ℕ) where
  before : Rows 9
  after_ : Rows 9
  issued : Image before after_ d S T A B l r child leaf root
  extends_ : Extends H K
  fresh_ : ∀i∈issued.ownedRows,i∉H.keys
  read : ∀i∈issued.ownedRows,K.lookup i=after_.lookup i
  coords : ∀i x y,word after_ i 0=some (.scalar x) → word after_ i 1=some (.scalar y) →
    word K i 0=some (.scalar x) ∧ word K i 1=some (.scalar y)

noncomputable def Wired.mounted (q : Wired H K d S T A B l r child leaf root) :
    Mounted H K d S T A B l r child leaf root :=
  ⟨H,K,q.image,q.extends_,q.owned_fresh,fun _ _ => rfl,fun _ _ _ u v => ⟨u,v⟩⟩

noncomputable instance : Coe (Wired H K d S T A B l r child leaf root)
    (Mounted H K d S T A B l r child leaf root) := ⟨Wired.mounted⟩

namespace Mounted
variable (q : Mounted H K d S T A B l r child leaf root)

abbrev fork := q.issued

theorem header {i} (hi : i∈[root,child,leaf]) : i∈q.issued.ownedRows :=
  List.mem_append_left _ (List.mem_append_left _ hi)

theorem private_ {i} (hi : i∈q.fork.lowerCache.rows++q.fork.upperCache.rows) :
    i∈q.issued.ownedRows := List.mem_append_left _ (List.mem_append_right _ hi)

theorem lower {i} (hi : i∈q.fork.lower.map Cell.addr) : i∈q.issued.ownedRows := by
  apply List.mem_append_right
  rw [List.map_append]
  exact List.mem_append_left _ hi

theorem upper {i} (hi : i∈q.fork.upper.map Cell.addr) : i∈q.issued.ownedRows := by
  apply List.mem_append_right
  rw [List.map_append]
  exact List.mem_append_right _ hi

theorem single (i) (hi : i∈q.issued.ownedRows) (f) :
    word K i f=word q.after_ i f := by rw [word,FingerTree.Code.read,q.read i hi];rfl

theorem coordinates {z : Cell} (old : Merger.Physical.Base q.after_ z)
    (f : Fin 9) (h : f=0 ∨ f=1) : word K z.base f=word q.after_ z.base f := by
  obtain ⟨v,rd,x,y⟩ := old
  have left : word q.after_ z.base 0=some (.scalar z.point.1) := Option.map_eq_some_iff.mpr ⟨_,rd,x⟩
  have right : word q.after_ z.base 1=some (.scalar z.point.2) := Option.map_eq_some_iff.mpr ⟨_,rd,y⟩
  obtain ⟨l,r⟩ := q.coords z.base z.point.1 z.point.2 left right
  rcases h with rfl|rfl
  · exact l.trans left.symm
  · exact r.trans right.symm

theorem lower_live {i} (hi : i∈q.fork.lowerCache.rows) : i∈K.keys := by
  have mem := q.fork.lowerCache.rows_live hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
  have h := List.mem_append_left q.fork.upperCache.rows hi
  exact Finmap.mem_of_lookup_eq_some ((q.read i (q.private_ h)).trans
    rd)

theorem upper_live {i} (hi : i∈q.fork.upperCache.rows) : i∈K.keys := by
  have mem := q.fork.upperCache.rows_live hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
  have h := List.mem_append_right q.fork.lowerCache.rows hi
  exact Finmap.mem_of_lookup_eq_some ((q.read i (q.private_ h)).trans
    rd)

end Mounted


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
