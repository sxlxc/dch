module
public import DCH.Unified.Merger.DisjointCore.LaneHook
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

def padIndex : Tag → ℝ
  | .boundary k => 1 + (boundaryIdx k).val
  | _ => 0

def allocate (b : Bool) (tag : Tag) : Micro := .seqList [
  .const (if b then 1 else 0) 9,.const tag.code 7,.const (padIndex tag) 10,
  .const (if tag == .demoted then 1 else 0) 11,
  .alloc 12,.write 12 0 5,.write 12 1 6,.write 12 2 7,.write 12 3 9,.write 12 4 11,.write 12 5 10,
  .alloc 13,.write 13 0 4,.write 13 2 12,.write 13 3 2,.write 13 4 9,.write 12 6 13]

def push (b : Bool) (tag : Tag) : Code := .seq 8 ((allocate b tag).toRoutine 8) (hook.toRoutine 8)

theorem push_runs {z : TaggedPoint} (init : State d b f vs s)
    (base : s.reg 4 = optPtr (baseOf d z)) (x : s.reg 5 = .scalar z.pt.1)
    (y : s.reg 6 = .scalar z.pt.2) :
    ∃ t v, (push b z.tag).Runs s t 38 (s.size+2) ∧ State d b f (v::vs) t ∧
      v.point = z ∧ Same s t := by
  let c := s.heap.keys.sup Nat.succ
  let seed : Loc := ⟨0,baseOf d z,c,0,b,z,none,none⟩
  let row : Row := ![Word.scalar z.pt.1,.scalar z.pt.2,.scalar z.tag.code,
    bit b,bit (z.tag == .demoted),.scalar (padIndex z.tag),.nil,.nil,.nil,.nil]
  let l := (s.heap.insert c row).keys.sup Nat.succ
  let v : Loc := {seed with addr := l}
  let u := ((((s.put 9 (bit b)).put 7 (.scalar z.tag.code)).put 10
    (.scalar (padIndex z.tag))).put 11 (bit (z.tag == .demoted)))
  let q : Mem := ⟨((u.put 12 (.ptr c)).put 13 (.ptr l)).reg,pair s.heap v (first vs)⟩
  have fr : l ∉ s.heap.insert c row := fresh_notMem_heap _
  have ne : c ≠ l := fun e => fr (Finmap.mem_insert.mpr (.inl e.symm))
  have ce : Function.update row 6 (.ptr l) = cacheRow v := by
    simp only [row,cacheRow,v,seed]
    cases z.tag <;> funext i <;> fin_cases i <;> rfl
  have ev : (allocate b z.tag).exec s = some q := by
    have e : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar z.pt.1))
        1 (.scalar z.pt.2)) 2 (.scalar z.tag.code)) 3 (bit b)) 4 (bit (z.tag == .demoted)))
        5 (.scalar (padIndex z.tag)) = row := by
      funext i;fin_cases i <;> rfl
    simp +decide [allocate,Step.seqList,Step.exec,Store.put,q,u,x,y,base,init.top,show s.heap.keys.sup Nat.succ = c from rfl,
      show (Word.scalar (if b then 1 else 0)) = bit b from rfl,
      show (Word.scalar (if z.tag = .demoted then 1 else 0)) = bit (z.tag == .demoted) by simp [bit],
      e,show (s.heap.insert c row).keys.sup Nat.succ = l from rfl,pair]
    erw [Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert,Option.bind_some,ce]
    rw [Finmap.insert_insert_of_ne _ ne.symm,Finmap.insert_insert]
    congr 3
    funext i
    fin_cases i <;> rfl
  obtain ⟨a,part,old⟩ := init.rows
  obtain ⟨na,nf⟩ := part.fresh (i:=c) (fresh_notMem_heap _)
  have p := part.insert nf (cacheRow v)
  obtain ⟨la,lf⟩ := p.fresh (i:=l) (by simpa only [Finmap.mem_insert] using fr)
  have made : Split q.heap (pair a v (first vs)) f := p.insert lf _
  obtain ⟨t,call,st,same⟩ := hook_runs made old na la rfl rfl ⟨rfl,rfl⟩
    (by simpa +decide [q,u,Store.put] using init.top)
    (by simpa +decide [q,u,Store.put] using init.start)
    (by simpa +decide [q,u,Store.put] using init.zero) (by simp +decide [q,u,Store.put,v])
  have alloc : ((allocate b z.tag).toRoutine 8).Runs s q 33 (s.size+2) := (Step.sound _ _ ev).1
  exact ⟨t,v,(Routine.seq_runs 8 alloc call).mono le_rfl (max_le le_rfl alloc.output_size),
    st,rfl,Same.trans (by simp +decide [Same,q,u,Store.put]) same⟩

end InitLane

end DCH.Unified.Merger.DisjointCore
