module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDelete
import Mathlib.Tactic

/-! Cross one raw edge, or skip a complete old cut using its right pin.
Only the first and the last hidden vertex are touched in the second case. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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


def deep (h : Heap) (v : Loc) := updField h (some v.addr) 7 (.scalar 1)

def retired (h : Heap) (root : ℕ) (d : Bool) (c : Cut) (p q : Option ℕ) (v z : Loc) :=
  deep (deep (unlinkedCut h root d c p q) v) z

structure Jump (h : Heap) (root : ℕ) (d : Bool) (c : Cut)
    (p q : Option ℕ) (v z r : Loc) : Prop where
  remove : Remove h root c p q
  pin : ∃ row, h.lookup c.addr = some row ∧ row 9 = .ptr r.cache
  cache : ∃ row, h.lookup r.cache = some row ∧ row 6 = .ptr r.addr
  last : ∃ row, h.lookup r.addr = some row ∧ row 3 = .ptr z.addr
  firstMem : v.addr ∈ unlinkedCut h root d c p q
  lastMem : z.addr ∈ unlinkedCut h root d c p q

def scan : Micro := .seqList [.read 0 1 5,.read 5 7 9]
def land : Micro := .seqList [.read 9 9 0,.read 0 6 0,.read 0 3 6]
def clear : Micro := .seq (.write 5 7 4) (.write 6 7 4)
def skip (d : Bool) : Micro := .seqList [land,release d,clear]
def hop (d : Bool) : Micro := .seq scan (.ifEq 9 8 (.copy 5 0) (skip d))

def Safe (root : ℕ) (r : Loc) (s : Mem) :=
  s.reg 1 = .ptr r.addr ∧ s.reg 2 = .ptr root ∧ s.reg 4 = .scalar 1 ∧ s.reg 8 = .nil

theorem clear_exec (one : s.reg 5 = .ptr v.addr) (two : s.reg 6 = .ptr z.addr)
    (mark : s.reg 4 = .scalar 1) (mv : v.addr ∈ s.heap) (mz : z.addr ∈ s.heap) :
    clear.exec s = some ⟨s.reg,deep (deep s.heap v) z⟩ := by
  let t : Mem := ⟨s.reg,deep s.heap v⟩
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mv
  have go : (Step.write 5 7 4).exec s = some t := by
    simp [Step.exec,t,one,mark,deep,updField,lk]
  have live : z.addr ∈ t.heap := by
    rw [←Finmap.mem_keys];simp [t,deep,Finmap.mem_keys,mz]
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  rw [clear,Step.exec,go,Option.bind_some]
  have e : t.reg 6 = .ptr z.addr := two
  have m : t.reg 4 = .scalar 1 := mark
  change _ = some (⟨t.reg,deep t.heap z⟩ : Mem)
  simp [Step.exec,e,m,deep,updField,rd]

theorem skip_exec (j : Jump s.heap root d c p q v z a)
    (pos : s.reg 5 = .ptr v.addr) (cut : s.reg 9 = .ptr c.addr) (safe : Safe root r s) :
    ∃ t, (skip d).exec s = some t ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr a.addr ∧ t.heap = retired s.heap root d c p q v z := by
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

inductive Hop (h : Heap) (root : ℕ) (d : Bool) (v : Loc) :
    Loc → Heap → Option Cut → Prop
  | edge (a : Loc) (rd : ∃ row, h.lookup v.addr = some row ∧ row 1 = .ptr a.addr)
      (nil : ∃ row, h.lookup a.addr = some row ∧ row 7 = .nil) : Hop h root d v a h none
  | jump (a y z : Loc) (c : Cut) (p q : Option ℕ)
      (rd : ∃ row, h.lookup v.addr = some row ∧ row 1 = .ptr y.addr)
      (tag : ∃ row, h.lookup y.addr = some row ∧ row 7 = .ptr c.addr)
      (jump : Jump h root d c p q y z a) : Hop h root d v a (retired h root d c p q y z) (some c)

theorem hop_exec {removed : Option Cut} (step : Hop s.heap root d v a g removed)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) :
    ∃ t, (hop d).exec s = some t ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr a.addr ∧ t.heap = g := by
  have n := safe.2.2.2
  cases step with
  | edge rd nil =>
    obtain ⟨_,lk,next_⟩ := rd
    obtain ⟨_,read,word⟩ := nil
    let t := ((s.put 5 (.ptr a.addr)).put 9 .nil).put 0 (.ptr a.addr)
    refine ⟨t,?_,safe,rfl,rfl,rfl⟩
    simp +decide [hop,scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,n,t]
  | jump y z c p q rd tag jump =>
    obtain ⟨_,lk,next_⟩ := rd
    obtain ⟨_,read,word⟩ := tag
    let u := (s.put 5 (.ptr y.addr)).put 9 (.ptr c.addr)
    have body : scan.exec s = some u := by
      simp +decide [scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,u]
    have ne : u.reg 9 ≠ u.reg 8 := by simp +decide [u,Store.put,n]
    rw [hop,Step.exec,body,Option.bind_some,Step.exec,ite_eq_right ne]
    exact skip_exec (s:=u) jump rfl rfl safe

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
