module

public import DCH.Unified.Merger.MergerReplace.Full
public import DCH.Unified.Merger.MergerReplace.SearchBuild
public import DCH.Unified.Merger.MergerReplace.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Search
open MergerBands PerturbBridge

def bank (side : Bool) : Fin 16 ↪ Fin regs :=
  ⟨fun i => Seed.bank side (Fin.castAdd 16 i), fun _ _ e => Fin.castAdd_inj.mp
    ((Seed.bank side).injective e)⟩

def fetch : Step regs 10 :=
  .seqList [.read 9 0 10,.read 10 2 (bank false 0),.read 10 1 (bank true 0)]

def call (side : Bool) : Code := RegisterMap.program build (bank side)
def both : Code := .seq 8 (fetch.toRoutine 8) (.seq 8 (call false) (call true))

variable {s : State} {d : Directory} {I : Inputs} {loc : LocatorTable} {phi root : ℕ}
    {h f : Rows 10}

theorem call_runs (side : Bool) {xs : List TaggedPoint}
    (a : Renew.Cursor s.heap (s.reg (bank side 0)) xs) :
    ∃ t g ads, (call side).Runs s t (70*xs.length+30) (s.size+xs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ Chain g xs ads ∧
      t.reg (bank side 3) = front ads ∧
      ∀ i, (∀ j, Seed.bank side j ≠ i) → t.reg i = s.reg i := by
  let u := RegisterMap.gather (bank side) s
  obtain ⟨v,g,ads,run,heap,sep,chain,first,_⟩ := build_runs (s:=u) a
  have go := RegisterMap.runs _ (bank side) s.reg run
  unfold u at go
  rw [RegisterMap.store_gather] at go
  refine ⟨_,g,ads,go,heap,sep,chain,?_,?_⟩
  · simp [RegisterMap.store,first]
  exact fun _ hi => RegisterMap.outside _ _ _ (fun j => hi (Fin.castAdd 16 j))

theorem fetch_runs (rep : IndexRep d root I loc phi h)
    (heap : s.heap = h ∪ f) (ptr : s.reg 9 = .ptr root) :
    ∃ u, (fetch.toRoutine 8).Runs s u 5 s.size ∧ u.heap = s.heap ∧
      u.reg 0 = s.reg 0 ∧ u.reg 9 = .ptr root ∧
      Renew.Cursor u.heap (u.reg (bank false 0)) (west I) ∧
      Renew.Cursor u.heap (u.reg (bank true 0)) (east I) := by
  obtain ⟨band,base,_,_,_,b,a,_⟩ := rep.parts
  obtain ⟨r,lk,field⟩ := Dispose.first a
  obtain ⟨v,_,_,read,right,left,_⟩ := b.families
  have inc : Seed.Contains h s.heap := fun _ _ l => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  have sub : Seed.Contains base s.heap := fun _ _ l => inc _ _ (a.contains _ _ l)
  let u := ((s.put 10 (.ptr band)).put (bank false 0) (v 2)).put (bank true 0) (v 1)
  have ev : fetch.exec s = some u := by
    simp +decide [fetch,Step.seqList,Step.exec,u,Store.put,ptr,inc _ _ lk,field,sub _ _ read]
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_⟩
  · simp +decide [u,Store.put]
  · simp +decide [u,Store.put,ptr]
  · rw [show u.reg (bank false 0) = v 2 by simp +decide [u,Store.put]]
    exact left.1.mono sub
  rw [show u.reg (bank true 0) = v 1 by simp [u,Store.put]]
  exact right.1.mono sub

theorem both_runs (rep : IndexRep d root I loc phi h)
    (heap : s.heap = h ∪ f) (ptr : s.reg 9 = .ptr root) :
    ∃ t l r xs ys, both.Runs s t (70*(I.left.length+I.right.length)+627)
        (s.size+I.left.length+I.right.length+8) ∧
      t.heap = r ∪ (l ∪ s.heap) ∧ r.Disjoint (l ∪ s.heap) ∧ l.Disjoint s.heap ∧
      Chain l (west I) xs ∧ Chain r (east I) ys ∧ t.reg 9 = .ptr root ∧
      t.reg 0 = s.reg 0 ∧ t.reg (bank false 3) = front xs ∧ t.reg (bank true 3) = front ys := by
  obtain ⟨u,go,hu,fst,dir,a,b⟩ := fetch_runs rep heap ptr
  obtain ⟨v,l,xs,one,hv,dl,x,lp,save⟩ := call_runs false a
  have inc : Seed.Contains u.heap v.heap := by rw [hv];exact fun _ _ => under dl
  have src : Renew.Cursor v.heap (v.reg (bank true 0)) (east I) := by
    rw [save (bank true 0) (fun j => (Seed.between j (Fin.castAdd 16 0)).symm)]
    exact b.mono inc
  obtain ⟨t,r,ys,two,ht,dr,y,rp,keep⟩ := call_runs true src
  rw [hv,hu] at ht dr
  rw [hu] at dl
  have us : u.size = s.size := by rw [Store.size,hu];rfl
  have sz := one.output_size
  have le : (west I).length = I.left.length+4 := by simp [west,wrap]
  have re : (east I).length = I.right.length+4 := by simp [east,wrap]
  refine ⟨t,l,r,xs,ys,(Routine.seq_runs 8 go (Routine.seq_runs 8 one two)).mono
    (by omega) (by omega),ht,dr,dl,x,y,?_,?_,?_,rp⟩
  · rw [keep _ (Seed.outside (by decide) true),save _ (Seed.outside (by decide) false),dir]
  · rw [keep _ (Seed.outside (by decide) true),save _ (Seed.outside (by decide) false),fst]
  exact (keep _ (Seed.between (Fin.castAdd 16 3))).trans lp

end Search

end DCH.Unified.Merger.MergerReplace
