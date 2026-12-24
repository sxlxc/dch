module

public import DCH.Hull.ChartSlotCompanionFramed
import Mathlib.Tactic

/-! Reduce the full extractor rebuild site on a represented chart to just the recursive calls on the retained child. -/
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

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

theorem stage_size (m : ExtractorMove.Mem) : (q.staged m).size=m.size := by
  simp [Store.size,staged,drained,saved,stripped_keys,set_keys]

theorem stage_arg (m : ExtractorMove.Mem) : (q.staged m).reg 12=m.reg 12 := rfl
theorem stage_report (m : ExtractorMove.Mem) : (q.staged m).reg 0=m.reg 0 := rfl

theorem enough (point : a.store=S∪T) (smaller : b.store⊆S∪T) :
    3*(3*(vertexFinset a.store∩vertexFinset (a.store∪(∅ : Finset Point))).card+
      (newlyVisible a.store b.store).length)+3 ≤ extra (S∪T) := by
  have sub (U : Finset Point) : vertexFinset U ⊆ U :=
    fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
  have one := Finset.card_le_card (Finset.inter_subset_left (s₁:=vertexFinset a.store)
    (s₂:=vertexFinset (a.store∪(∅ : Finset Point))))
  have two := Finset.card_le_card (sub a.store)
  have three := Finset.card_le_card
    ((Finset.sdiff_subset (s:=vertexFinset b.store) (t:=vertexFinset a.store)).trans
      ((sub b.store).trans smaller))
  have eq := congrArg Finset.card point
  rw [newlyVisible_length]
  unfold extra
  omega

noncomputable def site (entry : q.Entered rep m pivot send ps a)
    (recurse : q.Recurse rep m pivot send ps Q step live budget) :
    RebuildSite Q step live d send (q.staged m) a [] root child leaf pivot ps
      (m.size+budget+extra (S∪T)) where
  rep := q.Framed rep m pivot send ps
  cap := m.size+budget
  outer := q.fork.upper
  oldDir := q.fork.topDir
  oldL := q.fork.upperCache.l
  oldR := q.fork.upperCache.r
  A := q.fork.upperCache.a
  B := q.fork.upperCache.b
  entries := q.fork.upperCache.entries
  child := by simpa only [List.toFinset_nil,Recurse] using recurse
  first := (q.staged_header entry.extends_).1
  directory := (q.staged_header entry.extends_).2
  cache := by
    simp only [entry.points,List.toFinset_nil]
    exact q.armed_cache entry.extends_
  pre := by
    simp only [entry.points,List.toFinset_nil]
    refine ⟨q.initial entry,q.kept_view entry.extends_ entry.owners_,?_⟩
    rw [q.stage_size]
    omega
  results := fun _ _ ok => ok.result
  saved := fun _ _ ok => ok.returns
  pending := fun _ _ low ok => ok.pending low
  points := by rw [entry.points,List.toFinset_nil,Finset.union_empty,q.fork.upperHull.points]
  room := by
    intro h b ok
    have le := enough entry.points ok.smaller
    rw [List.toFinset_nil]
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
