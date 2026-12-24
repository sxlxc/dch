module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TransferLimits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Phase Engine Fusion Dispatch
variable {s u : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old : ℕ} {xs : List SiteData} {z : SiteData} {limit rays picks : ℕ}

theorem Phase.Valid.head_flag (ok : Phase.Valid s (z::xs) limit rays picks)
    (tag : action z = .terminal ∨ action z = .probe z.closed ∨ action z = .reopen) :
    saved s (arg 1) = {z with closed := true}.flags := by
  obtain ⟨_,_,p,q,l,r,w,_,data⟩ := ok.live .base
  obtain ⟨a,lo⟩ := data.lo
  obtain ⟨b,hi⟩ := data.hi
  obtain ⟨v,go,save,hp,ptr,tail,flags,root,code⟩ :=
    popAndClassifyRoutine_runs data.cur data.site lo hi
  have pop : Popped (ready s w) v z p q l r w :=
    ⟨hp,save,ptr,tail,flags,root,code,go.output_size⟩
  have eq : saved v (arg 1) = saved s (arg 1) := by
    rw [save]
    simp (disch := apply slots_ne; decide) only [ready,reg_saved,Store.put,Function.update_of_ne]
  rw [← eq]
  have local_ := data.localData v pop
  rcases tag with h|h|h <;> rw [h] at local_
  · cases local_ with | terminal data => exact data.flags
  · cases local_ with | probe data => exact data.flags
  cases local_ with | reopen data => exact data.probe.flags

theorem OpenedFrame.start_nil (input : OpenedFrame s d J G old []) :
    Phase.Valid s [] s.size 0 0 ∧ TapeAt s (Phase.input []) s.heap [] := by
  refine ⟨valid_nil input.head input.zero,⟨⟨∅,?_,Finmap.empty_union.symm,
    TieBookWrapper.emptySep _⟩,by simp,le_rfl⟩⟩
  rw [input.jobs_nil]
  exact .nil

end DCH.Unified.Merger.DisjointCoreTwoPhase
