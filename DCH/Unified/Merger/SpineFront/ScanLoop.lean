module
public import DCH.Unified.Merger.SpineFront.ScanStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open TaggedLane Release
variable {s : Machine} {v lo hi : Loc} {vs pre xs : List Loc} {k f : Heap} {owner : Option ℕ}

theorem scan_loop (path : Tagged k xs (fun _ _ => none)) (assets : Assets k xs)
    (ptr : LocCaches k xs) (sp : Split s.heap k f) (span : xs = pre ++ vs)
    (cur : s.reg 105 = after vs) (nil : s.reg 104 = .nil)
    (west : s.reg 106 = .ptr lo.cache)
    (left : s.reg 131 = optPtr owner) (right : s.reg 133 = optPtr hi.shortcut) :
    ∃ t, scanGuards.Runs s t (20*vs.length+1) s.size ∧ t.heap = s.heap ∧ t.reg 104 = .nil ∧
      Preserved s t ∧ t.reg 106 = .ptr (westGuard lo hi vs).cache ∧
      t.reg 107 = firstSeen owner (s.reg 107) vs := by
  induction vs generalizing pre s lo with
  | nil =>
    refine ⟨s,whileNeq_done (cur.trans nil.symm),rfl,nil,fun _ _ => rfl,west,?_⟩
    simp [firstSeen,firstCache,guardRowsExcept,optPtr]
  | cons v vs ih =>
    change s.reg 105 = .ptr v.node at cur
    have mv : v ∈ xs := by simp [span]
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path span
    obtain ⟨_,_,⟨⟨_,lk,_,tag⟩,_⟩,_⟩ := assets v mv
    obtain ⟨_,q,cache⟩ := ptr v mv
    cases Option.some.inj (lk.symm.trans q)
    obtain ⟨y,one,hp,head,empty,save,w,e⟩ := guard_step cur nil (sp.read rd) rfl
      (vs:=vs) rfl (sp.read lk) tag cache west left right
    have forward : xs = (pre ++ [v]) ++ vs := by simp [span]
    obtain ⟨t,go,heap,n,keep,last,first⟩ := ih (s:=y) (by rw [hp];exact sp) forward head empty w ((save 131 (by decide)).trans left)
      ((save 133 (by decide)).trans right)
    have ne : s.reg 105 ≠ s.reg 104 := by simp [cur,nil]
    have sz : y.size = s.size := by simp only [Store.size,hp]
    refine ⟨t,(whileNeq_step ne one go).mono (by simp only [List.length_cons];omega)
      (by simp [sz]),heap.trans hp,n,fun i m => (keep i m).trans (save i m),?_,?_⟩
    · rwa [west_cons] at last
    rwa [e,first_cons] at first

def startScan : Step 140 10 := .seqList [.clear 104,.read 126 2 106,.clear 107]
def endScan : Step 140 10 := .ifEq 107 104 (.read 127 2 107) .skip
def chooseGuards := Routine.seq 104 (startScan.toRoutine 104)
  (.seq 104 scanGuards (endScan.toRoutine 104))

theorem chooseGuards_runs (path : Tagged k xs (fun _ _ => none)) (assets : Assets k xs)
    (ptr : LocCaches k xs) (sp : Split s.heap k f) (cur : s.reg 105 = after xs)
    (lp : s.reg 126 = .ptr lo.addr) (rp : s.reg 127 = .ptr hi.addr)
    {l r : Row} (left : s.heap.lookup lo.addr = some l) (lc : l 2 = .ptr lo.cache)
    (right : s.heap.lookup hi.addr = some r) (rc : r 2 = .ptr hi.cache)
    (loTag : s.reg 131 = optPtr lo.shortcut) (hiTag : s.reg 133 = optPtr hi.shortcut) :
    ∃ t, chooseGuards.Runs s t (20*xs.length+16) s.size ∧ t.heap = s.heap ∧ Preserved s t ∧
      t.reg 106 = .ptr (westGuard lo hi xs).cache ∧ t.reg 107 = .ptr (eastGuard lo hi xs).cache := by
  let a := ((s.put 104 .nil).put 106 (.ptr lo.cache)).put 107 .nil
  have ev : startScan.exec s = some a := by
    simp +decide [startScan,Step.seqList,Step.exec,a,Store.put,lp,left,lc]
  have one : (startScan.toRoutine 104).Runs s a 6 s.size :=
    (Step.sound _ 104 ev).1.mono (by decide) le_rfl
  obtain ⟨y,go,hp,nil,keep,w,e⟩ := scan_loop path assets ptr (s:=a) sp (pre:=[]) rfl cur rfl
    (lo:=lo) rfl loTag hiTag
  have same : Preserved s y := by
    intro i m
    refine (keep i m).trans ?_
    unfold safe at m
    simp [a,Store.put,show i ≠ 104 by omega,show i ≠ 106 by omega,show i ≠ 107 by omega]
  have heap : y.heap = s.heap := hp
  have eq : y.reg 107 = firstCache lo.shortcut xs := e
  let t := y.put 107 (.ptr (eastGuard lo hi xs).cache)
  have last : endScan.exec y = some t := by
    have arg := (same 127 (by decide)).trans rp
    unfold t eastGuard
    rw [endScan,Step.exec,eq,nil,firstCache]
    cases hd : (guardRowsExcept lo.shortcut xs).head? with
    | none => simp [optPtr,Step.exec,arg,heap,right,rc]
    | some v =>
      rw [firstCache,hd] at eq
      simp [optPtr,Step.exec,Store.put]
      exact (show y = {y with reg := Function.update y.reg 107 (.ptr v.cache)} by
        rw [show Word.ptr v.cache = y.reg 107 from eq.symm,Function.update_eq_self])
  have two : (endScan.toRoutine 104).Runs y t 5 y.size := (Step.sound _ _ last).1.mono (by decide) le_rfl
  refine ⟨t,(Routine.seq_runs 104 one (Routine.seq_runs 104 go two)).mono (by omega)
    (max_le le_rfl (max_le one.output_size (go.output_size.trans one.output_size))),heap,?_,w,rfl⟩
  intro i m
  exact (Function.update_of_ne (show i ≠ 107 by unfold safe at m;omega) ..).trans (same i m)

end DCH.Unified.Merger.SpineFront
