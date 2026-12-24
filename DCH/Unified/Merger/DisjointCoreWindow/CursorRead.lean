module
public import DCH.Unified.Merger.DisjointCoreWindow.PacketSpan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Cursor

open TaggedLane
open FingerTree24Mut (Step)

def first (xs : List Loc) := front (xs.map Loc.addr)
def last (xs : List Loc) := optPtr (xs.map Loc.addr).getLast?

structure Slice (lane : List Loc) (head tail west east : Word) : Prop where
  interval : ∃ pre vs post, lane = pre ++ vs ++ post ∧
    head = first (vs ++ post) ∧ tail = last (pre ++ vs) ∧
    west = last pre ∧ east = first post

def load : Step 124 10 := .seqList [
  .read 17 4 2,.read 2 7 2,.read 18 3 3,.read 3 7 3]

variable {h : Heap} {lane pre vs post : List Loc} {j : PointerBridgeSearch.Links}
  {lo hi : Loc} {s : ArchivePath.State}

theorem edgeLocators (chain : Tagged h lane j) (e : lane = pre ++ vs ++ post)
    (west : pre ≠ []) (east : post ≠ []) :
    (∃ i r, after post = .ptr i ∧ h.lookup i = some r ∧ r 7 = first post) ∧
    (∃ i r, before pre = .ptr i ∧ h.lookup i = some r ∧ r 7 = last pre) := by
  constructor
  · cases post with
    | nil => contradiction
    | cons v us =>
      obtain ⟨_,_,_,_,rd⟩ := read chain e
      exact ⟨_,_,rfl,rd,rfl⟩
  cases pre using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs v =>
    obtain ⟨_,_,_,_,rd⟩ := read chain (show lane = xs ++ v :: (vs ++ post) by simp [e])
    exact ⟨v.node,_,by simp [before,optPtr],rd,by simp [last,List.getLast?_append,optPtr];rfl⟩

theorem load_exec (chain : Tagged s.heap ((pre ++ [lo]) ++ vs ++ hi :: post) j)
    (left : s.reg 17 = .ptr lo.node) (right : s.reg 18 = .ptr hi.node) :
    load.exec s = some ((s.put 2 (first (vs ++ hi :: post))).put 3 (last ((pre ++ [lo]) ++ vs))) := by
  obtain ⟨_,_,_,_,l⟩ := read chain
    (show _ = pre ++ lo :: (vs ++ hi :: post) by simp)
  obtain ⟨_,_,_,_,r⟩ := read chain rfl
  obtain ⟨i,_,a,b,c⟩ := (edgeLocators chain (vs:=[]) (pre:=pre ++ [lo])
    (post:=vs ++ hi :: post) (by simp) (by simp) (by simp)).1
  obtain ⟨k,_,d,e,f⟩ := (edgeLocators chain (vs:=[]) (pre:=(pre ++ [lo]) ++ vs)
    (post:=hi :: post) (by simp) (by simp) (by simp)).2
  simp only [List.append_assoc,List.singleton_append] at d
  simp +decide [load,Step.seqList,Step.exec,Store.put,left,right,l,r,searchRow,a,b,c,d,e,f]

def loadRoutine : Routine R_win 10 := (load.toRoutine 8).bank spare

theorem load_runs {s : Store R_win 10} {J : Inputs} {G : Finset Point}
    {b flip : Bool} {xs : List Point} (span : PacketSpan s J G b flip lo hi xs) :
    ∃ t, loadRoutine.Runs s t 7 s.size ∧ t.heap = s.heap ∧
      (∀ i : Fin 124, i ≠ 2 → i ≠ 3 → t.reg (win i) = s.reg (win i)) ∧
      ∃ pre vs post j, vs.map Loc.point = packet flip b xs ∧
        ((pre ++ [lo]) ++ vs ++ hi :: post).map Loc.point = source J G b ∧
        Tagged t.heap ((pre ++ [lo]) ++ vs ++ hi :: post) j ∧
        t.reg (win 2) = first (vs ++ hi :: post) ∧
        t.reg (win 3) = last ((pre ++ [lo]) ++ vs) ∧
        t.reg (win 22) = last (pre ++ [lo]) ∧ t.reg (win 23) = first (hi :: post) := by
  obtain ⟨l,r,w,e,pre,vs,post,j,pts,src,path⟩ := span
  have run := (Step.sound _ 8 (load_exec (s:=windowBank s) path l r)).1
  have go := (load.toRoutine 8).bank_runs (s.extra (R:=124) (K:=spare)) run
  rw [show (windowBank s).extend (s.extra (R:=124) (K:=spare)) = s from Store.extend_base _] at go
  refine ⟨_,go,rfl,?_,pre,vs,post,j,pts,src,path,?_,?_,?_,?_⟩
  · intro i x y;simp [win,Store.extend,Store.put,x,y,windowBank,Store.base]
  · simp +decide [win,Store.extend,Store.put]
  · simp [win,Store.extend,Store.put]
  · have eq : last (pre ++ [lo]) = .ptr lo.addr := by simp [last,List.getLast?_append,optPtr]
    rw [eq,← w];simp +decide [win,Store.extend,Store.put,windowBank,Store.base]
  change _ = Word.ptr hi.addr
  rw [← e];simp +decide [win,Store.extend,Store.put,windowBank,Store.base]

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow
