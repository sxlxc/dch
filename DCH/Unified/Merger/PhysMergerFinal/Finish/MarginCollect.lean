module
public import DCH.Unified.Merger.SpineCore.Extract
public import DCH.Unified.Merger.SpineFront.OutsideData
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

/-- The two archive heads and the outside portion of the spine after the
first extraction. The other header fields have already been updated. -/
structure Present (x : Data) (root : ℕ) (h : Heap) (l xs r : List ℕ) : Prop where
  heads : SpineFront.ExteriorArchives x h root
  off : root ∉ both (ArchivePath.archives x)
  walk : line h (l ++ (xs ++ r))
  unique : (l ++ (xs ++ r)).Nodup
  sub : l ++ (xs ++ r) ⊆ both (ArchivePath.archives x)

theorem Present.collect_exec (rd : Present x root h l xs r)
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 24) (sp : Split s.heap h f)
    (rootPtr : s.reg 31 = .ptr root) (cur : s.reg 5 = front (xs ++ r)) (stop : s.reg 6 = front r) :
    ∃ t, collect.exec s = some t ∧ Split t.heap h f ∧ ArchivePath.heads t (ArchivePath.archives x) ∧ Saved t h root l xs r := by
  obtain ⟨row,hdr,w,e⟩ := rd.heads.2
  let a := ArchivePath.archives x
  let u := ((s.put 0 .nil).put 3 (front (a false))).put 4 (front (a true))
  let v := u.put 7 (optPtr l.getLast?)
  have init : start.exec s = some u := by
    simp +decide [start,Step.seqList,Step.exec,rootPtr,sp.read hdr,Store.put,u,w,e,a]
  have rev := rd.walk.2
  have forward := rd.walk.1
  have nd := rd.unique
  have read : (Step.read 5 7 7).exec u = some v := by
    cases xs with
    | nil => simp at lo
    | cons i xs =>
      simp only [List.cons_append,List.reverse_append,List.reverse_cons,List.append_assoc,
        List.nil_append] at rev
      obtain ⟨row,lk,prev⟩ := Walk.head (l:=r.reverse ++ xs.reverse) (i:=i) (r:=l.reverse)
        (by simpa only [List.append_assoc] using rev : Walk h 7 _)
      have ptr : u.reg 5 = .ptr i := cur
      have lk' : u.heap.lookup i = some row := sp.read lk
      simp [Step.exec,ptr,lk',prev,front,v]
  obtain ⟨t,run,fr,dat⟩ := gather_exec (s:=v) (js:=SpineCore.Extract.slots) (by decide) (xs:=xs) (ys:=r)
    (by simpa [SpineCore.Extract.slots] using hi) (suffix_path forward) (List.nodup_append.mp nd).2.1 sp cur stop
  refine ⟨t,?_,by rw [fr.heap];exact sp,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [collect,Step.exec,init,Option.bind_some,Step.exec,read,Option.bind_some,run]
  · exact (fr.low 0 (by decide) (by decide)).trans rfl
  · exact (fr.low 3 (by decide) (by decide)).trans rfl
  · exact (fr.low 4 (by decide) (by decide)).trans rfl
  · exact (fr.low 31 (by decide) (by decide)).trans rootPtr
  · exact (fr.low 7 (by decide) (by decide)).trans rfl
  · exact (fr.low 6 (by decide) (by decide)).trans stop
  simpa [SpineCore.Extract.slots] using dat


end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
