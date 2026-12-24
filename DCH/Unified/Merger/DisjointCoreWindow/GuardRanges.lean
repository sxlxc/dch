module
public import DCH.Unified.Merger.DisjointCoreWindow.SideActivate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open TaggedLane
open FingerTree24Mut (Step)
open Cursor (Ends Slice first last ranges)

structure Interval where
  pre : List Loc
  lo : Loc
  body : List Loc
  hi : Loc
  post : List Loc

def Interval.lane (w : Interval) := (w.pre ++ [w.lo]) ++ w.body ++ w.hi :: w.post
def Interval.ends (w : Interval) : Cursor.Ends :=
  ⟨first (w.body ++ w.hi :: w.post),last ((w.pre ++ [w.lo]) ++ w.body),
    last (w.pre ++ [w.lo]),first (w.hi :: w.post)⟩

theorem Interval.slice (w : Interval) :
    Slice w.lane w.ends.head w.ends.tail w.ends.west w.ends.east :=
  ⟨w.pre ++ [w.lo],w.body,w.hi :: w.post,rfl,rfl,rfl,rfl,rfl⟩

def guards (s : State) (w : Interval) :=
  (∃ j, Tagged s.heap w.lane j) ∧ s.reg 17 = .ptr w.lo.node ∧ s.reg 18 = .ptr w.hi.node

def fetch : Step 124 10 :=
  .seq Cursor.load (.seq (.read 17 7 22) (.read 18 7 23))

def fetched (s : State) (e : Cursor.Ends) :=
  (((s.put 2 e.head).put 3 e.tail).put 22 e.west).put 23 e.east

theorem fetch_exec {s : State} {w : Interval} (at_ : guards s w) :
    fetch.exec s = some (fetched s w.ends) := by
  obtain ⟨⟨j,path⟩,l,r⟩ := at_
  obtain ⟨_,_,_,_,left⟩ := read path
    (show w.lane = w.pre ++ w.lo :: (w.body ++ w.hi :: w.post) by simp [Interval.lane])
  obtain ⟨_,_,_,_,right⟩ := read path (show w.lane = _ ++ w.hi :: w.post from rfl)
  have load := Cursor.load_exec (s:=s) path l r
  simp only [fetch,Step.exec,load,Option.bind_some]
  simp +decide [Store.put,l,r,left,right,fetched,Interval.ends,last,List.getLast?_append,
    searchRow,optPtr,first,front]

def stash (d : Bool) : Step 124 10 :=
  if d then .seqList [.copy 2 11,.copy 3 12,.copy 22 13,.copy 23 14]
  else .seqList [.copy 2 7,.copy 3 8,.copy 22 9,.copy 23 10]

def fill (d : Bool) : Step 124 10 := .seq fetch (stash d)

theorem fill_exec {s : State} {w : Interval} (at_ : guards s w) (d : Bool) :
    ∃ t, (fill d).exec s = some t ∧ t.heap = s.heap ∧ ranges t d = w.ends ∧
      ranges t (!d) = ranges s (!d) ∧
      ∀ i, i = 1 ∨ 15 ≤ i.val ∧ i.val ≤ 21 ∨ 24 ≤ i.val → t.reg i = s.reg i := by
  let u := fetched s w.ends
  let t := if d then (((u.put 11 w.ends.head).put 12 w.ends.tail).put 13 w.ends.west).put 14 w.ends.east
    else (((u.put 7 w.ends.head).put 8 w.ends.tail).put 9 w.ends.west).put 10 w.ends.east
  refine ⟨t,?_,by cases d <;> rfl,by cases d <;> rfl,by cases d <;> rfl,?_⟩
  · rw [fill,Step.exec,fetch_exec at_,Option.bind_some]
    cases d <;> rfl
  intro i m
  have ne (j : Port) (h : 2 ≤ j.val ∧ j.val ≤ 14 ∨ 22 ≤ j.val ∧ j.val ≤ 23) : i ≠ j := by omega
  cases d <;> simp [t,u,fetched,Store.put,ne 2 (by decide),ne 3 (by decide),
    ne 22 (by decide),ne 23 (by decide),ne 7 (by decide),ne 8 (by decide),
    ne 9 (by decide),ne 10 (by decide),ne 11 (by decide),ne 12 (by decide),
    ne 13 (by decide),ne 14 (by decide)]

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
