module
public import DCH.Unified.Merger.DisjointCoreWindow.EditSides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open FingerTree24Mut (Step)
open SideQueue

variable {data : Data} {zs : List SiteData} {q : Loc}

theorem DemotionSides.oldTag (out : DemotionSides r I J K G b p xs u f x data a lo hi zs v t)
    (edit : PerturbedEdit I K b p xs J G true) : a.pivot.point.tag = .left := by
  cases edit with
  | flip _ flags _ left right win =>
    obtain ⟨eq,off⟩ := TieBookWrapper.sharedLeader flags left right
    simp [out.pivot,real,win.symm.trans eq,off]

theorem DemotionSides.cache (out : DemotionSides r I J K G b p xs u f x data a lo hi zs v t)
    (mem : q ∈ x.all) : t.heap.lookup q.cache = some (cached (demoted a.pivot q)) := by
  obtain ⟨_,_,_,sp,_,_,lanes,_⟩ := out.result
  exact sp.read (lanes.caches q mem)

theorem DemotionSides.tagged_iff (out : DemotionSides r I J K G b p xs u f x data a lo hi zs v t)
    (edit : PerturbedEdit I K b p xs J G true) (mem : q ∈ x.all) :
    TaggedPointRow t.heap q.cache q.point ↔ q ≠ a.pivot := by
  have rd := out.cache mem
  constructor
  · rintro ⟨row,lk,_,_,code⟩ rfl
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    have old := out.oldTag edit
    simp [demoted,cached,cacheRow,lowerLoc,old,Tag.code] at code
  intro ne
  rw [demoted,ite_eq_right ne] at rd
  exact ⟨_,rd,rfl,rfl,rfl⟩

/-- All definitions use the same scalar reads, even after a tie flip. -/
def readDefinition (_flip : Bool) : Step 124 10 := .seqList [
  .read 0 0 2,.read 0 1 3,.read 0 2 4]

def readResult (s : ArchivePath.State) (q : Loc) :=
  ((s.put 2 (.scalar q.point.pt.1)).put 3 (.scalar q.point.pt.2)).put 4
    (.scalar q.point.tag.code)

theorem readPoint (flip : Bool) {s : ArchivePath.State} (cur : s.reg 0 = .ptr q.cache)
    (tag : TaggedPointRow s.heap q.cache q.point) :
    ((readDefinition flip).toRoutine 8).Runs s (readResult s q) 5 s.size := by
  obtain ⟨row,lk,px,py,code⟩ := tag
  have ev : (readDefinition flip).exec s = some (readResult s q) := by
    simp +decide [readDefinition,readResult,Step.seqList,Step.exec,Store.put,cur,lk,px,py,code]
  exact (Step.sound _ _ ev).1

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
