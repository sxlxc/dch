module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Hit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr)
namespace Scan

def record (d : Line) (a : Loc) (b : Option Loc) (rt : Option ℕ) : Line :=
  {d with hitA := some a, hitB := b, route := rt}

def writeHit (back : Bool) : Splitter.Micro := .seqList [
  .read 0 (boundField back) 6,.read 6 2 4,
  .write 4 2 11,.write 4 3 12,.write 4 4 14]

variable {s : Splitter.Mem} {z : SiteData} {back : Bool} {a : Loc} {b : Option Loc}
    {p q l r w stop : Word} {d : Line}

theorem writeHit_runs {rt : Option ℕ} (pos : s.reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (bound : s.heap.lookup (boundary z back).addr = some (boundRow (boundary z back) stop))
    (line : (boundary z back).line = some d) (rd : s.heap.lookup d.addr = some (lineRow d))
    (x : s.reg 11 = .ptr a.cache) (y : s.reg 12 = optPtr (b.map Loc.cache)) (route : s.reg 14 = optPtr rt) :
    ∃ t, ((writeHit back).toRoutine 27).Runs s t 15 s.size ∧
      t.heap = s.heap.insert d.addr (lineRow (record d a b rt)) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by
  have hdr : siteRow z p q l r w (boundField back) = .ptr (boundary z back).addr :=
    by cases back <;> rfl
  have ptr : boundRow (boundary z back) stop 2 = .ptr d.addr := by
    change optPtr ((boundary z back).line.map Line.addr) = _
    rw [line];rfl
  let u := (s.put 6 (.ptr (boundary z back).addr)).put 4 (.ptr d.addr)
  let t : Splitter.Mem := ⟨u.reg,s.heap.insert d.addr (lineRow (record d a b rt))⟩
  have ev : (writeHit back).exec s = some t := by
    simp +decide [writeHit,Step.seqList,Step.exec,Store.put,pos,head,hdr,bound,ptr,rd,
      x,y,route,t,u]
    congr 1
    funext i;fin_cases i <;> rfl
  exact ⟨t,(Step.sound _ _ ev).1.mono (by cases back <;> decide) le_rfl,rfl,rfl,rfl⟩

def commit (back : Bool) := Routine.seq 27 ((resolve back).toRoutine 27)
    ((writeHit back).toRoutine 27)

theorem commit_runs (pos : s.reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (bound : s.heap.lookup (boundary z back).addr = some (boundRow (boundary z back) stop))
    (line : (boundary z back).line = some d) (rd : s.heap.lookup d.addr = some (lineRow d))
    (hit : Hit s.heap back (s.reg 3) (s.reg 2) a b) :
    ∃ t rt, (commit back).Runs s t 41 s.size ∧
      t.heap = s.heap.insert d.addr (lineRow (record d a b rt)) ∧
      t.reg 0 = .ptr z.addr ∧ t.reg 1 = s.reg 1 := by
  obtain ⟨u,go,h,i,j,x,y,rt⟩ := resolve_runs (s:=s) rfl rfl hit
  obtain ⟨t,run,heap,cur,keep⟩ := writeHit_runs (i.trans pos) (h.symm ▸ head)
    (h.symm ▸ bound) line (h.symm ▸ rd) x y rt
  exact ⟨t,_,(Routine.seq_runs 27 go run).mono le_rfl (max_le le_rfl go.output_size),
    by rw [heap,h],cur.trans (i.trans pos),keep.trans j⟩

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
