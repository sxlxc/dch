module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentLayout
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardMiss
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open Dispatch Fusion
open scoped Classical

variable {s : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {xs : List SiteData} {side flip b : Bool} {pivot : Point}
    {L : List Point} {z : SiteData}

theorem TwoPhaseInput.first_reversal
    (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (tag : action z = .walk b) (miss : Walk.target s z b = .nil) :
    let y := Walk.fragment z
    let dead := cutHeap y .nil .nil
    ∃ t k frame, Phase.forwardBody.Runs s t k s.size ∧ Phase.Reach s (z::xs) t ⟨xs,[y],0,0⟩ ∧
      k ≤ siteReserve z + 140 ∧ (low t).reg 0 = front (xs.map SiteData.addr) ∧
      saved t (arg 3) = .ptr y.addr ∧ saved t (Emit.source 3) = .nil ∧
      Cuts dead y .nil .nil ∧ Split t.heap dead frame ∧
      (∀ i ∈ z.storage, i ∉ t.heap) ∧ ∀ i ∉ z.ids, t.heap.lookup i = s.heap.lookup i := by
  intro y dead
  obtain ⟨p,q,l,r,w,f,n,eq,hd,tree,phi,frame⟩ := input.open_walk tag
  obtain ⟨⟨_,_,_,_,i,j,_,lo,hi⟩,_⟩ := input.rows
  have site := input.sites z List.mem_cons_self
  have ptr : s.reg (port 0) = .ptr z.addr := input.head
  have nil {u} (pop : Popped (Phase.ready s w) u z p q l r w) : Walk.target u z b = .nil :=
    (pop.target site.separate b).trans miss
  have local_ {u} (pop : Popped (Phase.ready s w) u z p q l r w) :
      Walk.NoContact u z b p q l r w n f := by
    have data := (frame u pop).1
    exact ⟨(walk_open tag).2,data.cur,data.closed,data.zero,data.tail,tree,data.split,
      data.detached,data.head,phi,site.length⟩
  have prep := Phase.prepare_runs ptr hd
  have ready : SiteReady (Phase.ready s w) z p q l r w := by
    refine ⟨prep.2.2.2.2,hd,⟨i,lo⟩,⟨j,hi⟩,?_⟩
    intro u pop
    rw [tag]
    exact .reversed (nil pop) (local_ pop)
  obtain ⟨a,pop,call⟩ := Phase.dispatch_at ptr ready
  obtain ⟨t,k,two,heap,bank,head,pay⟩ := Walk.miss_runs pop.ptr (nil pop) (local_ pop) (Crossing.withFragment b)
  have out : LocalOutput (Phase.ready s w) a t z l r w (action z) [y] 0 := by
    rw [tag];exact .reversed (nil pop) (local_ pop) heap bank head
  rw [tag] at call
  obtain ⟨j,plain⟩ := Walk.miss_change pop.ptr (nil pop) (local_ pop) two
  have run : Phase.body.Runs s t (j+83) s.size := call branch le_rfl (plain.mono le_rfl pop.size)
  have reach := Phase.Reach.step (start:=s) (xs:=z::xs) (tail:=xs) (done:=[]) (tested:=0)
    (picked:=0) .base ready pop out (k:=j+83) (by rw [tag];exact run.mono le_rfl (Nat.le_add_right ..))
  rw [tag] at reach
  have nd := (List.nodup_flatMap.mp input.distinct).1 z List.mem_cons_self
  obtain ⟨cuts,⟨rem,part⟩,off,keep⟩ := Walk.fragment_layout site nd pop (frame a pop).1 .nil .nil
  have prev : saved a (arg 2) = .nil := by
    rw [pop.bank,← input.previous_nil]
    simp (disch := apply slots_ne; decide) only [Phase.ready,reg_saved,Store.put,Function.update_of_ne]
  have next : saved a (arg 3) = .nil := by
    rw [pop.bank,← input.initial]
    simp (disch := apply slots_ne; decide) only [Phase.ready,reg_saved,Store.put,Function.update_of_ne]
  rw [prev,next] at heap
  have zt : saved t (arg 9) = .nil := by
    rw [bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3),Walk.aimed_keep _ _ _ _ (by decide)]
    exact (local_ pop).zero
  have done := Crossing.commit_empty (s:=t) (by rw [bank,Function.update_of_ne
    (by decide : arg 2 ≠ arg 3),Walk.aimed_keep _ _ _ _ (by decide),prev]) zt
  have step := call Phase.forwardBranch (peak:=s.size) le_rfl (two.mono le_rfl pop.size)
  have full : Phase.forwardBody.Runs s t (k+83+1+1) s.size :=
    (Routine.seq_runs (port 27) step done).mono le_rfl (max_le le_rfl step.output_size)
  refine ⟨t,_,rem,full,?_,by omega,head.trans eq,by rw [bank];exact Function.update_self ..,
    ?_,cuts,heap.symm ▸ part,heap.symm ▸ off,heap.symm ▸ keep⟩
  · simpa only [Phase.next,Phase.pending,Phase.stored,y,Phase.miss_stored (walk_open tag).2,
      ite_true,List.nil_append,List.append_nil,Phase.selections] using reach
  rw [bank,Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3),
    Walk.aimed_keep _ _ _ _ (by decide),pop.bank,Phase.ready_fixed _ _ _ (by decide),input.events_nil]

end DCH.Unified.Merger.DisjointCoreTwoPhase
