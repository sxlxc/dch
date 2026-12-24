module
public import DCH.Unified.Merger.DisjointCoreFront.PatchVacant
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.PatchIndex
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore InitLane DisjointCoreCreate.IndexLane
open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr model)
open TieBookWrapper (leftRead rightRead)
variable {b low : Bool} {d : Directory} {s : Mem} {f h g : Heap}
  {w : Word} {vs : List Loc} {xs : List Point} {ads : List ℕ}


open IncidentLane
def start : Micro := .seqList [.clear 8,.clear 4,.ifEq 10 8 (.clear 0) (.read 10 7 0)]
def run := Routine.seq 8 (start.toRoutine 8) allocate

structure Installed (s t : Mem) (low b : Bool) (xs : List Point) : Prop where
  records : ∃ ys : List (Loc × IncidentRec),
    Book s.heap t.heap (t.reg 4) ys ∧
    (ys.map Prod.fst).reverse.map Loc.point = packet low b xs ∧
    (ys.map (fun z => z.1.addr)).Nodup ∧ (∀ z ∈ ys, z.2 = IncidentRec.blank z.2.addr)
  nil : t.reg 8 = .nil

theorem run_ok (a : PatchRows d b low xs f s) :
    ∃ t, run.Runs s t (9*xs.length+8) (s.size+xs.length) ∧ Installed s t low b xs := by
  obtain ⟨vs,p,nd,ok,hd⟩ := prepare a
  let y := ((s.put 8 .nil).put 4 .nil).put 0 (first vs)
  have ev : start.exec s = some y := by
    rcases hd with ⟨e,rfl⟩|⟨i,r,e,lk,n⟩
    · simp +decide [start,Step.seqList,Step.exec,Store.put,e,y,first,front,optPtr]
    simp +decide [start,Step.seqList,Step.exec,Store.put,e,y,lk,n]
  have one : (start.toRoutine 8).Runs s y 6 s.size := (Step.sound _ _ ev).1
  obtain ⟨t,ys,two,bk,order,blank,nil⟩ := allocate_runs (s:=y) (h:=s.heap) Book.nil ok nd rfl rfl
  have len : vs.length = xs.length := by simpa [packet] using congrArg List.length p
  rw [List.append_nil] at bk
  rw [len] at two
  refine ⟨t,(Routine.seq_runs 8 one two).mono (by omega)
    (max_le (Nat.le_add_right ..) le_rfl),⟨ys,bk,by rw [order,List.reverse_reverse,p],?_,blank⟩,nil⟩
  change (ys.map (Loc.addr ∘ Prod.fst)).Nodup
  rw [← List.map_map,order,List.map_reverse,List.nodup_reverse]
  exact nd

def rollback := Routine.seq 8 (rCopy 4 0) IncidentLane.release

theorem rollback_runs {t : Mem} (a : Installed s t low b xs) :
    ∃ u, rollback.Runs t u (11*xs.length+3) t.size ∧ u.heap = s.heap := by
  obtain ⟨⟨ys,bk,order,_⟩,nil⟩ := a
  have len : ys.length = xs.length := by simpa [packet] using congrArg List.length order
  obtain ⟨u,go,hp⟩ := release_runs (s:=t.put 0 (t.reg 4)) bk rfl rfl nil
  rw [len] at go
  exact ⟨u,(Routine.seq_runs 8 (rCopy_runs t 4 0) go).mono (by omega)
    (max_le le_rfl le_rfl),hp⟩

end DCH.Unified.Merger.DisjointCoreFront.PatchIndex
