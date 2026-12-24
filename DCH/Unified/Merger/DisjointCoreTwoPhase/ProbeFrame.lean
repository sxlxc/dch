module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open SplitterFast (fastSplitter)
open Dispatch Fusion
open scoped Classical

variable {s u : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old : ℕ} {xs : List SiteData} {z : SiteData} {p q l r w : Word} {f : Heap}

/-- The physical part of a probe, independent of the eventual geometric parameters. -/
structure ProbeFrame (u : State) (lane : List Loc) (z : SiteData) (p q l r w : Word)
    (f : Heap) : Prop where
  cur : saved u anchor = .ptr z.addr
  closed : saved u (arg 1) = {z with closed := true}.flags
  opened : saved u (arg 4) = {z with closed := false}.flags
  zero : saved u (arg 9) = .nil
  tail : saved u (arg 8) = w
  split : Split u.heap z.storage f
  detached : Archive.Detached f z
  head : f.lookup z.addr = some (siteRow z p q l r)
  reads : Reads (f.erase z.addr) lane z
  tree : if z.closed then ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
    else ∃ n, FingerTree24SplitJoin.Rep z.handle p q z.entries n z.storage ∧
      z.splitterPhi = fastSplitter.openPhi z.entries n

theorem OpenedFrame.probe_frame (input : OpenedFrame s d J G old (z::xs)) :
    ∃ p q l r w f, w = front (xs.map SiteData.addr) ∧ s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
      ∀ u, Popped (Phase.ready s w) u z p q l r w →
        ProbeFrame u (d.lane z.polarity) z p q l r w f := by
  obtain ⟨⟨_,_,_,_,a,b,site,low_,high⟩,_⟩ := input.rows
  have at_ := input.sites z List.mem_cons_self
  obtain ⟨g,part,reads,p,q,l,r,w,hd,tree⟩ := at_.tree
  have row := (swapSplit part).read hd
  have free := input.distinct
  rw [List.flatMap_cons,List.nodup_append,Phase.ids_eq] at free
  have nd := (List.nodup_cons.mp free.1).2
  have lowOff : z.lo.addr ∉ z.storage := fun m => (List.nodup_cons.mp nd).1
    (.tail _ (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m))))
  have highOff : z.hi.addr ∉ z.storage := fun m => (List.nodup_cons.mp
    (List.nodup_cons.mp nd).2).1 (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))
  rw [part.eq,Finmap.lookup_union_right lowOff] at low_
  rw [part.eq,Finmap.lookup_union_right highOff] at high
  let h := g.insert z.addr (siteRow z p q l r)
  have prep := Phase.prepare_runs (show s.reg (port 0) = .ptr z.addr from input.head) row
  refine ⟨p,q,l,r,w,h,congrFun (Option.some.inj (row.symm.trans site)) 9,row,?_⟩
  intro u pop
  have flags := input.flags z List.mem_cons_self
  have keep (i : Fin 10) (a : i ≠ 0) (b : i ≠ 8) (c : i ≠ 9) :
      saved u (arg i) = saved s (arg i) := by
    rw [pop.bank]
    have n0 : slot (arg i) ≠ slot anchor := slots_ne (fun e => a (Fin.ext e))
    have n8 : slot (arg i) ≠ slot (arg 8) := slots_ne (fun e => b (Fin.ext e))
    have n9 : slot (arg i) ≠ slot (arg 9) := slots_ne (fun e => c (Fin.ext e))
    simp only [Phase.ready,reg_saved,Store.put,Function.update_of_ne n0,
      Function.update_of_ne n8,Function.update_of_ne n9]
  have read : h.lookup z.addr = some (siteRow z p q l r) := Finmap.lookup_insert _
  obtain ⟨left,right,diff⟩ := at_.separate
  refine ⟨(congrFun pop.bank _).trans prep.2.1,(keep 1 (by decide) (by decide) (by decide)).trans flags.1,
    (keep 4 (by decide) (by decide) (by decide)).trans flags.2,
    (congrFun pop.bank _).trans prep.2.2.2.1,(congrFun pop.bank _).trans prep.2.2.1,?_,
    ⟨⟨_,_,_,_,_,read⟩,⟨a,(Finmap.lookup_insert_of_ne _ left.symm).trans low_⟩,
      ⟨b,(Finmap.lookup_insert_of_ne _ right.symm).trans high⟩,left,right,diff⟩,read,?_,tree⟩
  · rw [pop.heap]
    exact swapSplit ((swapSplit part).insert
      (fun m => part.sep _ m (Finmap.mem_of_lookup_eq_some hd)) _)
  apply reads.mono
  intro i data lk
  have ne := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1
  rw [Finmap.lookup_erase_ne ne] at lk ⊢
  exact (Finmap.lookup_insert_of_ne _ ne).trans lk

end DCH.Unified.Merger.DisjointCoreTwoPhase
