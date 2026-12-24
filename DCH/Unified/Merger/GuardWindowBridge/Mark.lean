module

public import DCH.Unified.Merger.GuardWindowBridge.Scan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Crossing
open SymbolicApply Cut
variable {s : Mem} {xs past : Entries} {b : Cut.Boundary}

def stamp (xs : Entries) (b : Cut.Boundary) :=
  Function.update (Function.update b.row 6
    (left b.x (xs.takeWhile (before b.x)) (rest b.x xs))) 7 (patchNextWord (rest b.x xs))

def enter : Step 16 10 := .seq (.read 1 5 4) (.copy 1 6)
def leave : Step 16 10 := .seqList [.write 1 6 7,.write 1 7 0,.read 1 9 1]
def body : CertRefine.Program := .seq 8 (enter.toRoutine 8) (.seq 8 scan (leave.toRoutine 8))

theorem splitPast (low : ∀ a ∈ past, a.2.pt.1 < b.x) (xs : Entries) :
    (past ++ xs).takeWhile (before b.x) = past ++ xs.takeWhile (before b.x) ∧
    rest b.x (past ++ xs) = rest b.x xs := by
  induction past with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨p,q⟩ := ih (fun _ m => low _ (.tail _ m))
    simp [rest] at q
    simp [rest,
      show before b.x a = true from decide_eq_true (low _ List.mem_cons_self),p,q]

theorem mark (rows : PatchListRows s.heap (patchNextWord xs) xs)
    (cur : s.reg 0 = patchNextWord xs) (prev : s.reg 2 = previous past)
    (addr : s.reg 1 = .ptr b.addr) (nil : s.reg 8 = .nil)
    (lk : s.heap.lookup b.addr = some b.row) (bound : b.row 5 = .scalar b.x)
    (low : ∀ a ∈ past, a.2.pt.1 < b.x) :
    ∃ t, body.Runs s t (12*width b.x xs+23) s.size ∧
      t.heap = s.heap.insert b.addr (stamp (past++xs) b) ∧
      t.reg 0 = patchNextWord (rest b.x xs) ∧ t.reg 1 = b.row 9 ∧
      t.reg 2 = previous (past++xs.takeWhile (before b.x)) ∧ t.reg 3 = s.reg 3 ∧
      t.reg 8 = .nil ∧ PatchListRows s.heap (patchNextWord (rest b.x xs)) (rest b.x xs) := by
  let u := (s.put 4 (.scalar b.x)).put 6 (.ptr b.addr)
  have ev : enter.exec s = some u := by
    simp +decide [enter,Step.exec,u,Store.put,addr,lk,bound]
  obtain ⟨v,go,eq,out,p,a,tail,c,d,n⟩ := Crossing.scan_runs (s:=u) (x:=b.x)
    (xs:=xs) (past:=past) rows (by simp +decide [u,Store.put,cur])
    (by simp +decide [u,Store.put,prev]) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put,nil]) (by simp +decide [u,Store.put,nil])
  have ptr : v.reg 1 = .ptr b.addr := by simp +decide [c,u,Store.put,addr]
  have h : v.heap = s.heap := eq
  let t : Mem := ⟨(v.put 1 (b.row 9)).reg,s.heap.insert b.addr (stamp (past++xs) b)⟩
  obtain ⟨l,r⟩ := splitPast low xs
  have last : leave.exec v = some t := by
    simp +decide [leave,Step.seqList,Step.exec,ptr,h,lk,out,a,t,stamp,l,r,Store.put]
  rw [out] at tail
  refine ⟨t,(Routine.seq_runs 8 (Step.sound _ 8 ev).1
    (Routine.seq_runs 8 go (Step.sound _ 8 last).1)).mono ?_ ?_,rfl,?_⟩
  · change 3+1+(12*width b.x xs+13+1+5) ≤ _;omega
  · change max s.size (max s.size v.size) ≤ _
    exact max_le le_rfl (max_le le_rfl (congrArg (fun m => m.keys.card) h).le)
  simp +decide [t,Store.put,out,p,d,u,n]
  exact tail

end Crossing

end DCH.Unified.Merger.GuardWindowBridge
