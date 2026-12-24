module

public import DCH.Merger.CreateForwardInstall
public import DCH.Merger.Machine.CreateCutJump
import Mathlib.Tactic

/-! The source header and local edge labels determine the first input at or after a left cut and the last input at or before a right cut, including exact contacts. -/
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

theorem head_equal (path : Thread heap root xs) (ord : sortedCells xs) (names : NamesAt xs p (get p))
    (split : xs=pre++u::post) (col : u.point.1=p.1) :
    anchor heap root get true p=some u.addr := by
  cases post with
  | nil => exact at_last path (by simp [split]) col.le _
  | cons w rest =>
    have arc : Sweep.SourceEdge xs u w := ⟨pre,w::rest,split,rfl⟩
    have sorted := ord
    rw [split] at sorted
    have hi : u.point.1<w.point.1 :=
      (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ List.mem_cons_self
    have found := at_edge path ord names arc ⟨col.le,col.symm.trans_lt hi⟩ true
    simpa [col] using found

theorem first_at (path : Thread heap root xs) (ord : sortedCells xs) (names : NamesAt xs p (get p))
    (split : xs=pre++u::post) (before : ∀c∈pre,c.point.1<p.1) (low : p.1≤u.point.1)
    (reach : ∃c∈xs,c.point.1≤p.1) :
    anchor heap root get true p=some u.addr := by
  rcases low.eq_or_lt with eq|lt
  · exact head_equal path ord names split eq.symm
  have ne : pre≠[] := by
    intro empty
    rw [empty,List.nil_append] at split
    obtain ⟨c,m,early⟩ := reach
    rw [split] at m ord
    rcases List.mem_cons.mp m with rfl|more
    · exact lt.not_ge early
    · exact (lt.trans ((List.pairwise_cons.mp ord).1 c more)).not_ge early
  obtain ⟨w,tail⟩ : ∃w,pre.getLast?=some w := ⟨_,List.getLast?_eq_some_getLast ne⟩
  have earlier := before w (List.mem_of_getLast? tail)
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp tail
  have arc : Sweep.SourceEdge xs w u := ⟨ys,u::post,by simpa using split,rfl⟩
  simpa [earlier] using at_edge path ord names arc ⟨earlier.le,lt⟩ true

theorem last_before (path : Thread heap root xs) (ord : sortedCells xs) (names : NamesAt xs p (get p))
    (split : xs=pre++u::post) (in_ : u.point.1≤p.1) (after : ∀c∈post,p.1<c.point.1) :
    anchor heap root get false p=some u.addr := by
  cases post with
  | nil => exact at_last path (by simp [split]) in_ _
  | cons w rest =>
    have arc : Sweep.SourceEdge xs u w := ⟨pre,w::rest,split,rfl⟩
    simpa using at_edge path ord names arc ⟨in_,after _ List.mem_cons_self⟩ false

theorem second_at (path : Thread heap root xs) (split : xs=pre++u::(mid++post))
    (in_ : ∀c∈mid,c.point.1≤g.hi) (after : ∀c∈post,g.hi<c.point.1) :
    (do
      let next ← follow heap u.addr 1
      let p ← payloadAt heap next
      if p.1≤g.hi then some p else none)=mid.head?.map Cell.point := by
  rw [next_at path split]
  cases mid with
  | nil =>
    cases post with
    | nil => rfl
    | cons x xs' =>
      have mem : x∈xs := split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have payload := payload_at (Chain.hasPayload path.cells mem)
      simp [payload,(after _ List.mem_cons_self).not_ge]
  | cons w tail =>
    have mem : w∈xs := split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have payload := payload_at (Chain.hasPayload path.cells mem)
    simp [payload,in_ _ List.mem_cons_self]

end ClipAccess

end DCH.Merger.Physical.PaperReplace
