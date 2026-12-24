module
public import DCH.Unified.Merger.DisjointCoreWindow.GuardedBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue CutList PacketSite Overlay DisjointCoreTwoPhase
open FingerTree24Mut (Step)
open Cursor (At keys)
variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs tail : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {z : SiteData}
  {S V T : Finset Point} {H : Finset Shortcut} {band : SiteBand S V H}

def prepareBand : Step R_win 10 := .seqList [.copy (win 0) (win 32),.copy (win 2) (win 33),
  .copy (win 3) (win 34),.copy (win 22) (win 35),.copy (win 23) (win 36)]

theorem prepareBand_runs (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v s t)
    (first : side zs (!b) = z :: tail)
    (regs : Cursor.BandRegisters (windowBank t) (data.lane b) T band) :
    ∃ y h rest, (prepareBand.toRoutine (win 8)).Runs t y 9 t.size ∧ y.heap = t.heap ∧
      ResumeInput (windowBank y) z h rest (front (tail.map SiteData.addr)) (data.lane b) ∧
      let e := Cursor.bandEnds (data.lane b) T band
      y.reg (win 33) = e.head ∧ y.reg (win 34) = e.tail ∧
      y.reg (win 35) = e.west ∧ y.reg (win 36) = e.east := by
  let y := ((((t.put (win 32) (t.reg (win 0))).put (win 33) (t.reg (win 2))).put
    (win 34) (t.reg (win 3))).put (win 35) (t.reg (win 22))).put (win 36) (t.reg (win 23))
  have ev : prepareBand.exec t = some y := rfl
  obtain ⟨_,graph⟩ := edit_graph out.edit.edit
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.routed.result
  obtain ⟨_,g,_,_,sp,_,_,_,_,rows,sites,_⟩ := out.station.frame
  have cl := sites z (by simp [first])
  obtain ⟨h,part⟩ := storage_split cl
  rw [first] at rows
  obtain ⟨⟨l,u,site,west,east⟩,_⟩ := rows
  have rd : At g z l u (front (tail.map SiteData.addr)) .nil .nil .nil .nil := ⟨site,west,east⟩
  have sep := sp.sep
  rw [part.eq,Finmap.disjoint_union_left] at sep
  have nd := route.unique
  rw [List.flatMap_append] at nd
  have one : ((side zs (!b)).flatMap keys).Nodup := by
    cases b
    · exact (List.nodup_append.mp nd).2.1
    exact (List.nodup_append.mp nd).1
  rw [first,List.flatMap_cons] at one
  refine ⟨y,h,_,(Step.sound _ _ ev).1,rfl,⟨⟨?_,(Finmap.disjoint_union_right ..).mpr
    ⟨part.sep,sep.1⟩⟩,sep.2,⟨l,u,rd.move ?_⟩,(List.nodup_append.mp one).1,?_,?_⟩,regs⟩
  · change t.heap = _
    rw [sp.eq,part.eq,Finmap.union_assoc]
  · intro i m
    have off := routed_off graph route (b:=!b) (z:=z) (by simp [first]) i m
    rw [part.eq,Finmap.lookup_union_right off]
  · change t.reg (win 0) = _
    rw [out.station.current,first];rfl
  change Cursor.Slice _ ((windowBank t).reg 2) ((windowBank t).reg 3)
    ((windowBank t).reg 22) ((windowBank t).reg 23)
  obtain ⟨one,two,three,four⟩ := regs
  rw [one,two,three,four]
  exact Cursor.band_slice ..

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
