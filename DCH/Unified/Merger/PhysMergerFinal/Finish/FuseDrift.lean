module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleanState
import Mathlib.Tactic

/-! Move to the far end of a marked run and retain its first cache. -/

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

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



inductive Drift (h : Heap) (v : Loc) : Loc → Prop
  | bare (read : ∃ row, h.lookup v.addr = some row ∧ row 7 = .nil) : Drift h v v
  | jump (z w : Loc) (c : Cut)
      (read : ∃ row, h.lookup v.addr = some row ∧ row 7 = .ptr c.addr)
      (pin : ∃ row, h.lookup c.addr = some row ∧ row 9 = .ptr w.cache)
      (cache : ∃ row, h.lookup w.cache = some row ∧ row 6 = .ptr w.addr)
      (last : ∃ row, h.lookup w.addr = some row ∧ row 3 = .ptr z.addr) : Drift h v z

def glance : Micro := .seqList [.read 0 2 7,.read 0 7 9,.ifEq 9 8 .skip (.seq land (.copy 6 0))]
def pick : Micro := .seq (.ifEq 0 1 (.clear 0) (.read 0 1 0)) (.write 7 8 8)
def wipeOne : Micro := .seq glance pick

theorem glance_exec (go : Drift s.heap v z)
    (rd : ∃ row, s.heap.lookup v.addr = some row ∧ row 2 = .ptr v.cache)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) :
    ∃ u, glance.exec s = some u ∧ Safe root r u ∧ u.reg 3 = s.reg 3 ∧
        u.reg 7 = .ptr v.cache ∧ u.reg 0 = .ptr z.addr ∧ u.heap = s.heap := by
  obtain ⟨_,lk,key⟩ := rd
  cases go with
  | bare read =>
    obtain ⟨_,rd,nil⟩ := read
    cases Option.some.inj (rd.symm.trans lk)
    let u := (s.put 7 (.ptr v.cache)).put 9 .nil
    refine ⟨u,?_,safe,rfl,rfl,pos,rfl⟩
    simp +decide [glance,Step.seqList,Step.exec,Store.put,u,pos,rd,key,nil,safe.2.2.2]
  | jump z w c read pin cache last =>
    obtain ⟨_,rd,tag⟩ := read
    cases Option.some.inj (rd.symm.trans lk)
    obtain ⟨_,c1,h1⟩ := pin
    obtain ⟨_,c2,h2⟩ := cache
    obtain ⟨_,c3,h3⟩ := last
    let u := ((((s.put 7 (.ptr v.cache)).put 9 (.ptr c.addr)).put 0 (.ptr w.addr)).put 6 (.ptr z.addr)).put 0 (.ptr z.addr)
    refine ⟨u,?_,safe,rfl,rfl,rfl,rfl⟩
    simp +decide [glance,land,Step.seqList,Step.exec,Store.put,u,pos,rd,key,tag,safe.2.2.2,
      c1,h1,c2,h2,c3,h3]

def Follow (g : Heap) (z r : Loc) (xs : List Loc) : Prop :=
  if z.addr = r.addr then xs = [] else ∃ row, g.lookup z.addr = some row ∧ row 1 = front (xs.map Loc.addr)

theorem wipeOne_runs (go : Drift s.heap v z)
    (rd : ∃ row, s.heap.lookup v.addr = some row ∧ row 2 = .ptr v.cache)
    (live : v.cache ∈ s.heap) (next : Follow s.heap z r xs)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) :
    ∃ t, (wipeOne.toRoutine 8).Runs s t 18 s.size ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
        t.reg 0 = front (xs.map Loc.addr) ∧ t.heap = updField s.heap (some v.cache) 8 .nil := by
  obtain ⟨u,exec,ok,left,key,cursor,hp⟩ := glance_exec go rd pos safe
  let w := front (xs.map Loc.addr)
  let t : Mem := ⟨(u.put 0 w).reg,updField s.heap (some v.cache) 8 .nil⟩
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp live
  have move : pick.exec u = some t := by
    unfold Follow at next
    split at next
    · rename_i same
      subst xs
      simp +decide [pick,Step.exec,Store.put,ok.1,ok.2.2.2,key,cursor,hp,lk,t,w,front,optPtr,same,updField]
    rename_i ne
    obtain ⟨_,rd,ptr⟩ := next
    simp +decide [pick,Step.exec,Store.put,ok.1,ok.2.2.2,key,cursor,hp,lk,t,w,ne,rd,ptr,updField]
  have ex : wipeOne.exec s = some t := by rw [wipeOne,Step.exec,exec,Option.bind_some,move]
  exact ⟨t,(Step.sound _ _ ex).1.mono (by decide) le_rfl,ok,left,rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
