module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSkipPins
import Mathlib.Tactic

/-! One physical step across a clear edge or a shortcut. The routine visits the first marked point while bypassing all the others. -/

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

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}


open SpineCore

def skipPins : Micro := .seqList [.read 9 9 0,.read 0 6 0,.read 5 2 5,.write 5 8 8]
def shiftPins : Micro := .seq scan (.ifEq 9 8 (.copy 5 0) skipPins)
def wipePin : Micro := .ifEq 0 1 .skip (.seq (.read 0 2 5) (.write 5 8 8))
def pinStep : Micro := .seq shiftPins wipePin

theorem pointer_cache (a : Reusable x I root h g) (m : v ∈ x.lane d) :
    (∃ row, g.lookup v.addr = some row ∧ row 2 = .ptr v.cache) ∧
    ∃ row, g.lookup v.cache = some row ∧ row 6 = .ptr v.addr := by
  obtain ⟨_,_,pos⟩ := List.append_of_mem m
  obtain ⟨_,rd,key,_⟩ := line a.state pos
  obtain ⟨_,lk,back⟩ := (cache a.state m).1
  exact ⟨⟨_,a.compressed.read rd,(compress_other (by decide)).trans key⟩,
    _,(a.compressed.outside (off_addr (b:=d) a.state m).2.2).trans lk,back⟩

theorem shiftPins_exec {del : Option Cut} (a : Reusable x I root h s.heap)
    (ok : Allowed x h) (lane : x.lane d = pre ++ l::(mid ++ z::tail))
    (one : Chunk x h d l mid z del)
    (pos : s.reg 0 = .ptr l.addr) (safe : Safe root r s) :
    ∃ t, shiftPins.exec s = some t ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr z.addr ∧ t.heap = rinse s.heap mid := by
  have fr := Frame.init a.state (a.links d) a.compressed
  have n := safe.2.2.2
  obtain ⟨west,east,block⟩ := one
  cases del with
  | none =>
    change mid = [] at block
    subst mid
    change x.lane d = pre ++ l::z::tail at lane
    obtain ⟨_,lk,next_⟩ := fr.next lane
    obtain ⟨⟨_,read,word⟩,_⟩ := fr.head lane west (by simp)
    rw [east] at word
    change _ = Word.nil at word
    let t := ((s.put 5 (.ptr z.addr)).put 9 .nil).put 0 (.ptr z.addr)
    refine ⟨t,?_,safe,rfl,rfl,rfl⟩
    simp +decide [shiftPins,scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,n,t]
  | some c =>
    obtain ⟨mc,pin,_,ne,marks⟩ := block
    cases mid with
    | nil => contradiction
    | cons y ys =>
      have pp : x.lane d = pre ++ l::y::(ys++z::tail) := lane
      obtain ⟨_,lk,next_⟩ := fr.next pp
      obtain ⟨⟨row,read,word⟩,_⟩ := fr.head pp west (by simp)
      rw [marks y List.mem_cons_self] at word
      change row 7 = .ptr c.addr at word
      obtain ⟨⟨_,re,ptr⟩,_,old,_⟩ := pointer_cache (d:=d) (v:=y) a (by simp [lane])
      cases Option.some.inj (re.symm.trans read)
      obtain ⟨_,ck,back⟩ := (pointer_cache (d:=d) (v:=z) a (by simp [lane])).2
      obtain ⟨_,cut,_,_,_,key⟩ := (fr.deck.pins c mc _ _ pin).2
      let t := (s.put 5 (.ptr y.addr)).put 9 (.ptr c.addr)
      have go : scan.exec s = some t := by
        simp +decide [scan,Step.seqList,Step.exec,Store.put,pos,lk,next_,read,word,t]
      have diff : t.reg 9 ≠ t.reg 8 := by simp +decide [t,Store.put,n]
      let v := ((t.put 0 (.ptr z.cache)).put 0 (.ptr z.addr)).put 5 (.ptr y.cache)
      let k := updField s.heap (some y.cache) 8 .nil
      have same := rinse_block a.state (ok.packed a.compressed)
        (pre:=pre++[l]) (tail:=z::tail) (d:=d) (by simp [lane]) marks
      refine ⟨⟨v.reg,k⟩,?_,safe,rfl,rfl,same.symm⟩
      rw [shiftPins,Step.exec,go,Option.bind_some,Step.exec,ite_eq_right diff]
      simp +decide [skipPins,Step.seqList,Step.exec,Store.put,cut,key,ck,back,read,ptr,n,t,v,k,
        updField,old]

theorem wipePin_exec (a : Reusable x I root h s.heap) (m : z ∈ x.lane d)
    (pos : s.reg 0 = .ptr z.addr) (safe : Safe root r s) :
    ∃ t, wipePin.exec s = some t ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr z.addr ∧ t.heap = rinse s.heap (if z.addr = r.addr then [] else [z]) := by
  rw [wipePin,Step.exec,pos,safe.1]
  by_cases eq : z.addr = r.addr
  · rw [ite_eq_left (congrArg Word.ptr eq),ite_eq_left eq]
    exact ⟨s,rfl,safe,rfl,pos,rfl⟩
  rw [ite_eq_right (by simp [eq]),ite_eq_right eq]
  obtain ⟨⟨_,rd,key⟩,_,lk,_⟩ := pointer_cache a m
  refine ⟨⟨(s.put 5 (.ptr z.cache)).reg,rinse s.heap [z]⟩,?_,safe,rfl,pos,rfl⟩
  simp +decide [Step.exec,Store.put,rd,key,lk,pos,safe.2.2.2,rinse,updField]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
