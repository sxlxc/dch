module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningLines
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

structure SiteFacts (h : Heap) (x : Data) (z : SiteData) : Prop where
  plain : z.owner = none
  separate : z.addr ≠ z.lo.addr ∧ z.addr ≠ z.hi.addr ∧ z.lo.addr ≠ z.hi.addr
  lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → h.lookup l.addr = some (lineRow l)
  payload : z.inner.Sublist (x.lane z.polarity)
  length : z.keys.length = z.inner.length
  closed : z.closed = true → z.entries ≠ []
  tree : ∃ rest, Split h z.storage rest ∧
    (∀ i ∉ z.storage.keys, rest.lookup i = h.lookup i) ∧
    ∃ p q l r w, rest.lookup z.addr = some (siteRow z p q l r w) ∧
      if z.closed then ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
      else ∃ n, Rep z.handle p q z.entries n z.storage ∧
        z.splitterPhi = fastSplitter.openPhi z.entries n

open Opening SideQueue CutList RetireQueue SearchBounds DisjointCoreTwoPhase
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}
variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem Scanned.site {z : SiteData} (hit : z ∈ ys) : SiteFacts t.heap x z := by
  obtain ⟨y,my,j,del,w,e,ch,row⟩ := out.batch.source hit
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit.edit.edit
  obtain ⟨_,k,_,_,part,_,_,_,_,_,cl,_⟩ := out.edit.station.frame
  have live := cl y my
  have nd := (List.nodup_flatMap.mp out.frame.unique).1 z hit
  have keysND := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp nd).1).1).1).1
  have closed (h : z.closed = true) : ∃ c, fastSplitter.closed z.handle z.entries c
      z.splitterPhi z.storage := (ch.retained h).symm ▸ live.tree
  obtain ⟨rest,sp,keep,l,r,lk,rep⟩ := row.tree nd closed
  have orig : ∃ d, ∃ u ∈ x.archive d, y = reset (unowned u) := by
    obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.edit.routed.result
    obtain ⟨y₀,mem,_,rfl⟩ := mem_side.mp my
    obtain ⟨old,mo,rfl⟩ := List.mem_map.mp (route.order.subset mem)
    rcases List.mem_append.mp (List.mem_filter.mp mo).1 with left|right
    · exact ⟨false,old,left,rfl⟩
    exact ⟨true,old,right,rfl⟩
  obtain ⟨d,old,mem,eq⟩ := orig
  refine ⟨ch.owner.trans (by rw [eq];rfl),?_,?_,?_,?_,?_,rest,sp,keep,l,r,_,_,_,lk,rep⟩
  · simpa [and_assoc] using keysND
  · intro line pos
    have lineId := line_id (line_mem pos)
    have still := ((out.batch.exact out.edit.queue.1.unique).2 line.addr).mp
      (List.mem_flatMap.mpr ⟨z,hit,lineId⟩)
    rw [ch.bounds.1,ch.bounds.2] at pos
    rw [out.log.fixed _ (line_off out.edit.queue.1.unique my (line_mem pos)) still.2]
    apply part.read
    rcases pos with west|east
    · exact (live.lo.2.2 _ west).2.2.1
    exact (live.hi.2.2 _ east).2.2.1
  · obtain ⟨_,logic⟩ := out.edit.edit.edit.history.1
    obtain ⟨_,cert⟩ := logic.cert.exists
    have pol : z.polarity = d :=
      (Handoff.same_polarity (y:=z) (z:=y) (congrArg Prod.fst ch.flags)).trans
        (by rw [eq];exact (cert.directions d).polarity old mem)
    rw [pol,ch.payload.1,eq]
    exact ((graph.resident d).trees _ mem).1
  · rw [ch.payload.1,ch.payload.2,live.length]
  intro c nil
  obtain ⟨col,tree⟩ := closed c
  rcases (show SplitterFast.closed _ _ _ _ _ from tree) with ⟨no,_⟩|⟨ne,_⟩
  · obtain ⟨_,_,_,_,⟨i,ptr,_⟩,_⟩ := ch.mode c
    rw [ch.retained c,ptr] at no
    contradiction
  exact ne nil

end DCH.Unified.Merger.DisjointCoreWindow
