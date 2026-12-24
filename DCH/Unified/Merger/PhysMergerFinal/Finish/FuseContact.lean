module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTracking
import Mathlib.Tactic

/-! A marked step ends at the last covered locator. Its successor can be the first marked locator of another shortcut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

variable {n : ℕ} {gone : List Cut} {removed : Option Cut}

private theorem skip_last (j : Jump s.heap root d c p q v z a)
    (pos : s.reg 5 = .ptr v.addr) (cut : s.reg 9 = .ptr c.addr) (safe : Safe root r s) :
    ∃ t, (skip d).exec s = some t ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 6 = .ptr z.addr ∧ t.heap = retired s.heap root d c p q v z := by
  obtain ⟨_,lk,key⟩ := j.pin
  obtain ⟨_,rd,back⟩ := j.cache
  obtain ⟨_,rl,last⟩ := j.last
  let u := (s.put 0 (.ptr a.addr)).put 6 (.ptr z.addr)
  have go : land.exec s = some u := by
    simp +decide [land,Step.seqList,Step.exec,Store.put,cut,lk,key,rd,back,rl,last,u]
  have rm := release_exec (s:=u) d j.remove cut safe.2.1 safe.2.2.2
  let t : Mem := ⟨(loaded u c p q).reg,unlinkedCut s.heap root d c p q⟩
  have wipe := clear_exec (s:=t) (v:=v) (z:=z) pos rfl safe.2.2.1 j.firstMem j.lastMem
  refine ⟨⟨t.reg,deep (deep t.heap v) z⟩,?_,safe,rfl,rfl,rfl⟩
  simp only [skip,Step.seqList]
  rw [Step.exec,go,Option.bind_some,Step.exec,rm,Option.bind_some]
  exact wipe

def advance (d : Bool) : Micro :=
  .seq scan (.ifEq 9 8 (.seq (.copy 5 0) color) (.seq (skip d) (.copy 6 0)))

inductive Motion (h : Heap) (root : ℕ) (d : Bool) (r v : Loc) :
    Loc → Heap → Prop
  | edge (a : Loc) (rd : ∃ row, h.lookup v.addr = some row ∧ row 1 = .ptr a.addr)
      (nil : ∃ row, h.lookup a.addr = some row ∧ row 7 = .nil) :
      Motion h root d r v a (tint h a r)
  | jump (a y z : Loc) (c : Cut) (p q : Option ℕ)
      (rd : ∃ row, h.lookup v.addr = some row ∧ row 1 = .ptr y.addr)
      (tag : ∃ row, h.lookup y.addr = some row ∧ row 7 = .ptr c.addr)
      (jump : Jump h root d c p q y z a) :
      Motion h root d r v z (retired h root d c p q y z)

theorem advance_runs (step : Motion s.heap root d r v a g)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) :
    ∃ t, ((advance d).toRoutine 8).Runs s t 41 s.size ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr a.addr ∧ t.heap = g := by
  have bound {t} (e : (advance d).exec s = some t) :
      ((advance d).toRoutine 8).Runs s t 41 s.size :=
    (Step.sound _ _ e).1.mono (by cases d <;> decide) le_rfl
  have nil := safe.2.2.2
  cases step with
  | edge a rd blank =>
    obtain ⟨_,lk,next_⟩ := rd
    obtain ⟨_,read,word⟩ := blank
    let u := ((s.put 5 (.ptr a.addr)).put 9 .nil).put 0 (.ptr a.addr)
    let t : Mem := ⟨u.reg,tint s.heap a r⟩
    refine ⟨t,bound ?_,safe,rfl,rfl,rfl⟩
    by_cases eq : a.addr = r.addr
    · simp +decide [advance,scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,nil,
        color,safe.1,t,u,tint,←eq]
    simp +decide [advance,scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,nil,
      color,safe.1,safe.2.2.1,t,u,tint,eq,deep,updField]
  | jump end_ y z c p q rd tag j =>
    obtain ⟨_,lk,next_⟩ := rd
    obtain ⟨_,read,word⟩ := tag
    let u := (s.put 5 (.ptr y.addr)).put 9 (.ptr c.addr)
    have body : scan.exec s = some u := by
      simp +decide [scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,u]
    have ne : u.reg 9 ≠ u.reg 8 := by simp +decide [u,Store.put,nil]
    obtain ⟨t,go,ok,left,cur,hp⟩ := skip_last (s:=u) j rfl rfl safe
    refine ⟨t.put 0 (.ptr a.addr),bound ?_,ok,left,rfl,hp⟩
    rw [advance,Step.exec,body,Option.bind_some,Step.exec,ite_eq_right ne,
      Step.exec,go,Option.bind_some,Step.exec,cur]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
