module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentTour
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

def choose : Micro := .ifEq 5 1 (.ifEq 6 3 (.copy 4 7) (.copy 3 7)) (.copy 4 7)

def ends : Micro := .seq (.write 3 6 0) (.write 4 6 0)

theorem select_runs (nil : s.reg 1 = .nil) (z : SiteData) (u w : Word) :
    (choose.toRoutine 8).Runs (loaded s z u w) ((loaded s z u w).put 7 (start z w)) 3 s.size := by
  have ev : choose.exec (loaded s z u w) = some ((loaded s z u w).put 7 (start z w)) := by
    cases own : z.owner <;> by_cases e : w = .ptr z.lo.vertex.addr <;>
      simp +decide [choose,Step.exec,Store.put,loaded,start,tag,optPtr,own,nil,e]
  exact (Step.sound _ _ ev).1

theorem ends_runs (cur : s.reg 0 = .ptr z.addr) (l : s.reg 3 = .ptr z.lo.vertex.addr)
    (r : s.reg 4 = .ptr z.hi.vertex.addr) (live : z.lo.vertex.addr ∈ s.heap.keys)
    (high : Read s.heap z.hi.vertex.addr 1 w) :
    (ends.toRoutine 8).Runs s
      ⟨s.reg,stamp (stamp s.heap z.lo.vertex.addr z.addr) z.hi.vertex.addr z.addr⟩ 3 s.size := by
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  obtain ⟨q,rd,_⟩ := high.move (same _ z.lo.vertex.addr z.addr) (by decide)
  have ev : ends.exec s = some
      ⟨s.reg,stamp (stamp s.heap z.lo.vertex.addr z.addr) z.hi.vertex.addr z.addr⟩ := by
    simp +decide [ends,Step.exec,l,r,cur,lk,stamp,updField] at rd ⊢
    rw [rd];rfl
  exact (Step.sound _ _ ev).1

def visit : TieBookWrapper.Code := .seq 8 (load.toRoutine 8) (.seq 8 (choose.toRoutine 8)
  (.seq 8 (ends.toRoutine 8) (.seq 8 loop ((.copy 2 0 : Micro).toRoutine 8))))

theorem visit_runs (a : Ready s.heap z u) (cur : s.reg 0 = .ptr z.addr)
    (nil : s.reg 1 = .nil) :
    ∃ t, visit.Runs s t (5*z.inner.length+25) s.size ∧
      t.heap = applyAll s.heap (touch z) ∧ t.reg 0 = u ∧ t.reg 1 = .nil := by
  obtain ⟨w,read,go⟩ := a.route
  let y := (loaded s z u w).put 7 (start z w)
  let g := stamp s.heap z.lo.vertex.addr z.addr
  let t : Mem := ⟨y.reg,stamp g z.hi.vertex.addr z.addr⟩
  have one := load_runs a cur read
  have two := select_runs nil z u w
  have three := ends_runs (s:=y) cur rfl rfl a.live read
  have sub : Same s.heap t.heap := (same _ _ _).trans (same _ _ _)
  have start_ : t.reg 7 = start z w := by simp [t,y,Store.put]
  obtain ⟨v,four,hp,keep⟩ := tour_runs (go.move sub) cur start_ rfl
  have five : ((.copy 2 0 : Micro).toRoutine 8).Runs v (v.put 0 (v.reg 2)) 1 v.size :=
    (Step.sound _ _ rfl).1
  have sz : t.size ≤ s.size := three.output_size
  have vs := four.output_size
  have n := List.length_dropLast (xs:=z.inner)
  exact ⟨_,(Routine.seq_runs _ one (Routine.seq_runs _ two (Routine.seq_runs _ three
    (Routine.seq_runs _ four five)))).mono (by omega) (by
      change max s.size (max s.size (max s.size (max t.size v.size))) ≤ s.size
      omega),hp,
    (show (v.put 0 (v.reg 2)).reg 0 = v.reg 2 by simp [Store.put]).trans keep.2.2,
    keep.2.1.trans nil⟩

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
