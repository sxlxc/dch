module

public import DCH.Merger.CreateForwardInstall
public import DCH.Merger.Machine.ReverseCrossRead
public import DCH.Merger.Machine.ScanLabelWindow
public import DCH.Merger.Machine.SourceLinks
import Mathlib.Tactic

/-! Read the first, second and last original inputs behind a shortcut. The shell addresses come from the two clipped records, with the source header handling the terminal column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

def follow (h : Storage) (i : ℕ) (f : Fin 9) : Option ℕ := do
  let .ptr k ← read h i f | none
  return k

/-- At the left cut, use the endpoint at the queried column, or the
right shell of the containing edge. At the right cut always use its
left shell. The header gives the sole answer at the last column. -/
def anchor (h : Storage) (root : ℕ) (get : Point → EdgeNames) (first : Bool) (p : Point) :
    Option ℕ := do
  let last ← follow h root 8
  let z ← payloadAt h last
  if z.1≤p.1 then return last
  let (i,j) ← get p
  let u ← payloadAt h i
  return if first && decide (u.1<p.1) then j else i

def samples (h : Storage) (root : ℕ) (get : Point → EdgeNames) (g : CutGuard) : ShortcutRuns.Links :=
  let i := anchor h root get true (facePoint g.cut g.lo)
  let j := anchor h root get false (facePoint g.cut g.hi)
  ⟨i.bind (payloadAt h), (do
    let u ← i
    let next ← follow h u 1
    let p ← payloadAt h next
    if p.1≤g.hi then some p else none),j.bind (payloadAt h)⟩

theorem last_at (path : Thread heap root xs) (end_ : xs.getLast?=some u) :
    follow heap root 8=some u.addr ∧ payloadAt heap u.addr=some u.point := by
  have cell := payload_at (Chain.hasPayload path.cells (List.mem_of_getLast? end_))
  have last := path.backward.1
  simp [nextAt,end_,List.head?_reverse,List.getLast?_map] at last
  exact ⟨by simp [follow,last],cell⟩

theorem next_at (path : Thread heap root xs) (eq : xs=pre++u::post) :
    follow heap u.addr 1=post.head?.map Cell.addr := by
  have link := path.forward.2
  rw [eq,List.map_append,links_append] at link
  have found := link.2.1
  cases post <;> simp [nextAt] at found <;> simp [follow,found]

theorem last_bound (ordered : sortedCells xs) (m : u∈xs) :
    ∃last,xs.getLast?=some last ∧ u.point.1≤last.point.1 := by
  have ne := List.ne_nil_of_mem m
  obtain ⟨last,h⟩ : ∃z,xs.getLast?=some z := ⟨_,List.getLast?_eq_some_getLast ne⟩
  refine ⟨last,h,?_⟩
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp h
  rcases List.mem_append.mp m with before|here
  · exact ((List.pairwise_append.mp ordered).2.2 _ before _ List.mem_cons_self).le
  · rw [List.mem_singleton.mp here]

theorem at_last (path : Thread heap root xs) (end_ : xs.getLast?=some u)
    (after : u.point.1≤p.1) (first : Bool) :
    anchor heap root get first p=some u.addr := by
  obtain ⟨next,cell⟩ := last_at path end_
  simp [anchor,next,cell,after]

theorem at_edge (path : Thread heap root xs) (ord : sortedCells xs) (names : NamesAt xs p (get p))
    (arc : Sweep.SourceEdge xs u w) (span_ : p.1∈Ico u.point.1 w.point.1) (first : Bool) :
    anchor heap root get first p=some (if first && decide (u.point.1<p.1) then w.addr else u.addr) := by
  obtain ⟨last,stop_,hi⟩ := last_bound ord arc.members.2
  obtain ⟨end_,value⟩ := last_at path stop_
  have one := payload_at (Chain.hasPayload path.cells arc.members.1)
  have before := (span_.2.trans_le hi).not_ge
  simp [anchor,end_,value,before,names u w arc span_,namesOf,one]

end ClipAccess

end DCH.Merger.Physical.PaperReplace
