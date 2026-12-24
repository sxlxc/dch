module

public import DCH.Unified.Merger.DirectLinks.Hull
public import DCH.Unified.Merger.DirectLinks.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Paint (Stream Away)

/-- Initial directory with two open descriptors, in the order installed
by Build.add false followed by Build.add true. -/
def Heads (h : Rows 10) (dir : ℕ) (xs ys : List Site) (w z : Word) :=
  ∃ i j a b c d u v r l p q, h.lookup dir = some r ∧
    r 0 = .ptr i ∧ r 1 = .ptr a ∧ r 2 = .ptr c ∧
    h.lookup i = some u ∧ u 1 = .ptr j ∧ u 4 = Paint.start Site.leaf .nil ys ∧
    h.lookup j = some v ∧ v 4 = Paint.start Site.leaf .nil xs ∧
    h.lookup a = some l ∧ l 4 = .ptr b ∧
    h.lookup b = some p ∧ p 4 = Paint.start Site.node w xs ∧
    h.lookup c = some q ∧ q 4 = .ptr d ∧
    ∃ y, h.lookup d = some y ∧ y 4 = Paint.start Site.node z ys

structure Fresh (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (h : Rows 10) (xs ys : List Site) : Prop where
  rep : PhysRep d dir I loc phi h
  root : ∃ i r, MergerReplaceCycle.Shared.Route h dir i ∧ h.lookup i = some r ∧
    r 0 = front xs ∧ r 1 = front ys ∧ r 2 = Search.front (I.visible.map loc.locate)
  left : Lane h I false xs
  right : Lane h I true ys
  streams : ∃ w z, Heads h dir xs ys w z ∧ Stream h w xs ∧ Stream h z ys
  unique : (addresses (xs ++ ys)).Nodup
  away : Away (xs ++ ys)
  published : ∀ p ∈ I.visible, ∃ a ∈ xs ++ ys, a.point = p ∧ a.addr = loc.locate p
  bases : ∀ a ∈ xs ++ ys, ∀ r, h.lookup a.addr = some r → r 0 = .ptr (d.base a.point)

namespace Paint

def enter : Step regs 10 := .seqList [
  .read 9 0 2,.read 2 0 3,.read 3 0 4,.read 4 0 17,.read 4 1 18,.read 4 2 19,
  .read 2 4 20,.read 2 1 2,.read 2 4 13,
  .read 9 1 12,.read 12 4 12,.read 12 4 12,
  .read 9 2 21,.read 21 4 21,.read 21 4 21,
  .copy 17 10,.clear 11,.clear 8]

def swap : Step regs 10 := .seqList [.copy 18 10,.clear 11,.copy 21 12,.copy 20 13]
def reset : Step regs 10 := .seq (.copy 17 10) (.copy 18 11)

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {s : State} {h f : Rows 10} {xs ys : List Site} {w z : Word}

theorem enter_runs (fresh : Fresh d dir I loc phi h xs ys) (hd : Heads h dir xs ys w z)
    (heap : s.heap = h ∪ f) (top : s.reg 9 = .ptr dir) :
    ∃ t, (enter.toRoutine 8).Runs s t 35 s.size ∧ t.heap = s.heap ∧
      t.reg 10 = front xs ∧ t.reg 11 = .nil ∧ t.reg 12 = start Site.node w xs ∧
      t.reg 13 = start Site.leaf .nil xs ∧ t.reg 17 = front xs ∧ t.reg 18 = front ys ∧
      t.reg 19 = Search.front (I.visible.map loc.locate) ∧ t.reg 20 = start Site.leaf .nil ys ∧
      t.reg 21 = start Site.node z ys ∧ t.reg 8 = .nil ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨i,j,a,b,c,e,u,v,r,l,p,q,lr,ri,ra,rc,lu,uj,uy,lv,vx,ll,lb,lp,px,lq,qe,y,ly,yz⟩ := hd
  obtain ⟨root,row,⟨index,band,x,link,base,lx,ix,lk,bb,ld,dr⟩,rd,left,right,hull⟩ := fresh.root
  obtain rfl := Option.some.inj (lx.symm.trans lr)
  obtain rfl := Word.ptr.inj (ix.symm.trans ri)
  obtain rfl := Option.some.inj (lk.symm.trans lu)
  have inc : Seed.Contains h s.heap := fun _ _ m => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some m),m]
  let t := (((((((((((((((((s.put 2 (.ptr index)).put 3 (.ptr band)).put 4 (.ptr root)).put
    17 (front xs)).put 18 (front ys)).put 19 (row 2)).put 20 (link 4)).put 2 (.ptr j)).put
    13 (v 4)).put 12 (.ptr a)).put 12 (.ptr b)).put 12 (p 4)).put 21 (.ptr c)).put 21
    (.ptr e)).put 21 (y 4)).put 10 (front xs)).put 11 .nil).put 8 .nil
  have ev : enter.exec s = some t := by
    simp +decide [enter,Step.seqList,Step.exec,t,Store.put,top,inc _ _ lr,ri,ra,rc,
      inc _ _ lu,uj,bb,inc _ _ ld,dr,inc _ _ rd,left,right,inc _ _ lv,
      inc _ _ ll,lb,inc _ _ lp,inc _ _ lq,qe,inc _ _ ly]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put,uy,vx,px,yz,top,hull]⟩

end Paint

end DCH.Unified.Merger.DirectLinks
