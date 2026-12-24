module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Pairing
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Output
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open GuardWindowBridge Schedule PerturbCmp DisjointCoreBack
namespace Engine

variable {s t : State} {xs zs : List SiteData} {one two : Limits} {I J : Inputs}
  {K G : Finset Point} {L : List Point} {work m : ℕ} {js : List Fusion.Job}
  {a b : Phase.Queue} {raw : List Event} {d : WindowData} {old : ℕ}

/-- The packed jobs preserve the forward endpoints in reverse archive
order. Charge the selections directly to the two phase counters. -/
theorem Trace.joined_bill (trace : Trace side s t xs one two I J K G L work js a b zs m raw)
    (ends : ∀ j ∈ js, j.revLo.kind = .equality ∧ j.revHi.kind = .equality)
    (initial : Phase.origins xs ⊆ selectedSites d.windowSites) :
    work + archiveReserve zs.reverse + archiveReserve b.done +
      extra_core * (newlySelected d.windowSites zs.reverse b.done).card ≤
    archiveReserve xs + C_tp *
      (1 + zs.length + b.done.length + volume js + a.tested + b.tested + m + raw.length) := by
  have carry := Fusion.packed_names trace.packed ends
  rw [Phase.origins_reverse] at carry
  have sel := Nat.mul_le_mul_left extra_core (trace.selection_bound carry initial)
  rw [← trace.units_eq]
  exact (Nat.add_le_add_left sel _).trans
    (trace.bill.trans (Nat.add_le_add_left (estimate ..) _))

/-- The header addresses and the exact list cursor from each drain.
Also expose the heap split at the point where retirement starts. -/
theorem Trace.publication (trace : Trace side s t xs one two I J K G L work js a b zs m raw)
    (input : OpenedFrame s d J G old xs) :
    ∃ u w frame phy pool es,
      saved u (arg 3) = front (a.done.map SiteData.addr) ∧
      saved w (arg 3) = front (b.done.map SiteData.addr) ∧
      (∀ z ∈ a.done ++ b.done, Phase.Archived z) ∧
      Cleanup.Pending w frame phy m pool es raw I J K G ∧
      Cleanup.finish.Runs w t (Cleanup.cost m raw.length) w.size ∧
      t.size + raw.length + m = w.size + (Emit.collect raw []).length ∧
      ∀ {τ : Params} {A B : List Point} {U V : Finset Shortcut} {g},
        DirectoryAt w frame phy g es raw →
        Archive.Publication τ A B V zs.reverse → Archive.Publication τ B A U b.done →
        (∀ z ∈ zs.reverse ++ b.done, Clean frame z ∧ List.Disjoint z.ids (raw.map Event.slot)) →
        TwoPhaseOutput t τ A B U V zs.reverse b.done (Emit.collect raw []) I J K G L := by
  obtain ⟨u,v,w,f,ys,i,j,k,frame,phy,pool,es,_,_,_,go,_,first,_,_,last,pre,out,
    nil,ptr,size,fr⟩ := trace.stages
  have start : saved (candidates side v) (arg 3) = .nil := by
    have ne {i j : Fin R_core} (d : i.val ≠ j.val) : slot i ≠ slot j :=
      fun h => d (Nat.add_left_cancel (congrArg Fin.val h))
    change (candidates side v).reg (slot (arg 3)) = _
    simp (disch := apply ne; decide) only
      [candidates,Store.put,Function.update_of_ne,Function.update_self]
  refine ⟨u,w,frame,phy,pool,es,first.visited.cursor input.initial,last.visited.cursor start,
    fun z m => (List.mem_append.mp m).elim (first.settled.1 z) (last.settled.1 z),pre,go,size,?_⟩
  intro τ A B U V g dir left right rows
  obtain ⟨rest,queue⟩ := queue_ready pre out nil ptr fr dir
  refine ⟨left.certified,right.certified,?_,⟨rest,phy,queue⟩,out.schedule,out.small⟩
  intro z m
  obtain ⟨clean,apart⟩ := rows z m
  exact clean.move fun i mem => fr i (apart mem)

end Engine

end DCH.Unified.Merger.DisjointCoreTwoPhase
