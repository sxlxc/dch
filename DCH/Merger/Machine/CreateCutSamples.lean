module

public import DCH.Merger.CreateForwardInstall
public import DCH.Merger.Machine.CreateCutAnchors
import Mathlib.Tactic

/-! The old shortcut may have moved since its creation. Sample its current closed extent in the source using the clipped endpoint labels and three point payloads. -/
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

structure Band (xs pre mid post : List Cell) (T : Finset Point) (g : CutGuard) : Prop where
  split : xs=pre++mid++post
  left : ∀z∈pre,z.point.1<g.lo
  right : ∀z∈post,g.hi<z.point.1
  center : ∀z∈mid,z.point.1∈Icc g.lo g.hi
  points : mid.map Cell.point=run T g
  nonempty : mid≠[]
  reach : ∃c∈xs,c.point.1≤g.lo

theorem cut_band (points : xs.map Cell.point=UpperChain T) (live : g.cut.effective T)
    (extent : g.cut.extent (upperClosure T)=Icc g.lo g.hi) :
    ∃pre mid post,Band xs pre mid post T g := by
  have partition := points.trans (column_partition (UpperChain T) (upperChain_increasing T) g.width)
  obtain ⟨first,post,eq,init,last⟩ := List.map_eq_append_iff.mp partition
  obtain ⟨pre,mid,split,low,body⟩ := List.map_eq_append_iff.mp init
  have first_ (z) (m : z∈pre) : z.point.1<g.lo := by
    have mem : z.point∈leftPart (UpperChain T) g.lo := low ▸ List.mem_map_of_mem m
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  have last_ (z) (m : z∈post) : g.hi<z.point.1 := by
    have mem : z.point∈rightPart (UpperChain T) g.hi := last ▸ List.mem_map_of_mem m
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  have body_ : mid.map Cell.point=run T g := by
    rw [body]
    apply List.filter_congr
    intro u _
    exact Bool.eq_iff_iff.mpr (by simp [ShortcutGuardScan.CutHits])
  have center (z) (m : z∈mid) : z.point.1∈Icc g.lo g.hi :=
    (in_run.mp (body_ ▸ List.mem_map_of_mem m)).2
  obtain ⟨p,v,h⟩ := live
  have hit : p.1∈g.cut.extent (upperClosure T) := by
    obtain ⟨y,py,mem⟩ := v.1
    exact ⟨y,h.le.trans py,mem⟩
  have pm : p∈run T g := in_run.mpr ⟨v,show p.1∈Icc g.lo g.hi from extent ▸ hit⟩
  have lo : facePoint g.cut g.lo∈upperClosure T :=
    (show g.lo∈g.cut.extent (upperClosure T) by rw [extent];exact ⟨le_rfl,g.width⟩)
  have reach := (closure_iff_roof.mp lo).1.1
  rw [←points] at reach
  obtain ⟨z,m,early⟩ := reach
  obtain ⟨c,cm,rfl⟩ := List.mem_map.mp m
  refine ⟨pre,mid,post,eq.trans (by rw [split]),first_,last_,center,body_,?_,c,cm,early⟩
  exact fun e => by rw [←body_,e] at pm;cases pm

theorem Band.sample (cut : Band xs pre mid post T g) (path : Thread heap root xs) (ord : sortedCells xs)
    (lower : NamesAt xs (facePoint g.cut g.lo) (get (facePoint g.cut g.lo)))
    (upper : NamesAt xs (facePoint g.cut g.hi) (get (facePoint g.cut g.hi))) :
    (samples heap root get g).Rep (run T g) := by
  have split := cut.split
  have end_ := cut.nonempty
  have last : (anchor heap root get false (facePoint g.cut g.hi)).bind (payloadAt heap)=
      mid.getLast?.map Cell.point := by
    obtain ⟨z,eq⟩ : ∃z,mid.getLast?=some z := ⟨_,List.getLast?_eq_some_getLast end_⟩
    have mz := List.mem_of_getLast? eq
    have stored : z∈xs := split.symm ▸ List.mem_append_left _ (List.mem_append_right _ mz)
    obtain ⟨ys,shape⟩ := List.getLast?_eq_some_iff.mp eq
    have whole : xs=(pre++ys)++z::post := by rw [split,shape];simp
    rw [last_before path ord upper whole (cut.center z mz).2 cut.right,eq]
    exact payload_at (Chain.hasPayload path.cells stored)
  rw [←cut.points]
  cases mid with
  | nil => exact (end_ rfl).elim
  | cons z rest =>
    have whole : xs=pre++z::(rest++post) := by simpa using split
    have lower_ := first_at path ord lower whole cut.left (cut.center z List.mem_cons_self).1 cut.reach
    have stored : z∈xs := whole.symm ▸ List.mem_append_right _ List.mem_cons_self
    have second := second_at (g:=g) path whole
      (fun w wm => (cut.center _ (List.mem_cons_of_mem _ wm)).2) cut.right
    refine ⟨?_,?_,?_⟩
    · simp [samples,lower_,payload_at (Chain.hasPayload path.cells stored)]
    · simp only [samples,lower_,List.map_cons,List.tail_cons,List.head?_map]
      exact second
    · rw [List.getLast?_map]
      exact last

end ClipAccess

end DCH.Merger.Physical.PaperReplace
