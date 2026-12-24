module
public import DCH.Unified.Merger.SpineCore.Unlinked
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {x : Data} {h f : Heap} {root : ℕ} {l xs r : List ℕ} {s t : State}

structure Saved (s : State) (h : Heap) (root : ℕ) (l xs r : List ℕ) : Prop where
  rootPtr : s.reg 31 = .ptr root
  before : s.reg 7 = optPtr l.getLast?
  after : s.reg 6 = front r
  data : slots.map (readSlot s) = record h xs 24

theorem Saved.keep (a : Saved s h root l xs r) (eq : ArchivePath.keep s t) :
    Saved t h root l xs r := by
  refine ⟨(eq _ (by decide)).trans a.rootPtr,(eq _ (by decide)).trans a.before,
    (eq _ (by decide)).trans a.after,?_⟩
  rw [←a.data]
  apply List.map_congr_left
  intro j _
  simp only [readSlot,eq (dst j) (by simp only [dst];omega),eq (east j) (by simp only [east];omega),
    eq (west j) (by simp only [west];omega)]

def collect : Step 124 10 := .seq start (.seq (.read 5 7 7) (gather slots))

theorem collect_exec (rd : Ready x root h) (eq : addresses x = l ++ (xs ++ r))
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 24) (sp : Split s.heap h f)
    (rootPtr : s.reg 31 = .ptr root) (cur : s.reg 5 = front (xs ++ r)) (stop : s.reg 6 = front r) :
    ∃ t, collect.exec s = some t ∧ Split t.heap h f ∧ heads t (archives x) ∧ Saved t h root l xs r := by
  let a := archives x
  let u := ((s.put 0 .nil).put 3 (front (a false))).put 4 (front (a true))
  let v := u.put 7 (optPtr l.getLast?)
  have init : start.exec s = some u := by
    simp +decide [start,Step.seqList,Step.exec,rootPtr,sp.read rd.header,Store.put,u];rfl
  have rev := rd.walk.2
  have forward := rd.walk.1
  have nd := rd.unique
  rw [eq] at rev forward nd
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
  obtain ⟨t,run,fr,dat⟩ := gather_exec (s:=v) (js:=slots) (by decide) (xs:=xs) (ys:=r)
    (by simpa [slots] using hi) (suffix_path forward) (List.nodup_append.mp nd).2.1 sp cur stop
  refine ⟨t,?_,by rw [fr.heap];exact sp,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [collect,Step.exec,init,Option.bind_some,Step.exec,read,Option.bind_some,run]
  · exact (fr.low 0 (by decide) (by decide)).trans rfl
  · exact (fr.low 3 (by decide) (by decide)).trans rfl
  · exact (fr.low 4 (by decide) (by decide)).trans rfl
  · exact (fr.low 31 (by decide) (by decide)).trans rootPtr
  · exact (fr.low 7 (by decide) (by decide)).trans rfl
  · exact (fr.low 6 (by decide) (by decide)).trans stop
  simpa [slots] using dat


end Extract

end DCH.Unified.Merger.SpineCore
