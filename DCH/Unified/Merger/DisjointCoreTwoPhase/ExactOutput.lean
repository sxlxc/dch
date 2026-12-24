module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Reclaimed
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionHandoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
open Engine Emit

/-- The same physical run works at all sufficiently small perturbations.
The split fixes the surviving heap independently of the event order. -/
theorem Cleanup.finish_publication {s : State} {frame phy g base : Heap} {m : ℕ}
    {raw : List Event} {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point}
    {L : List Point} {q : Point} {side flip : Bool} {xs ys : List SiteData}
    {A B : Params → List Point} {U V : Params → Finset Shortcut}
    (edit : PerturbedEdit I K side q L J G flip)
    (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (dir : DirectoryAt s frame phy g es raw) (part : Split frame (eventHeap raw) base)
    (ready : ∀ z ∈ xs ++ ys, Clean base z)
    (left : ∀ᶠ τ in levels, Archive.Publication τ (A τ) (B τ) (V τ) xs)
    (right : ∀ᶠ τ in levels, Archive.Publication τ (B τ) (A τ) (U τ) ys) :
    let events := collect raw []
    ∃ t, Cleanup.finish.Runs s t (Cleanup.cost m raw.length) s.size ∧
      Split t.heap (eventHeap events) base ∧
      t.size + raw.length + m = s.size + events.length ∧
      (∀ z ∈ xs ++ ys, Clean t.heap z) ∧
      (∃ f, Nonempty (QueueInput (queueMem t) events f phy)) ∧
      events.length ≤ 2*L.length+12 ∧
      ∀ᶠ τ in levels, TwoPhaseOutput t τ (A τ) (B τ) (U τ) (V τ) xs ys events I J K G L := by
  obtain ⟨t,go,split,queue,out,sz⟩ := Cleanup.finish_exact edit pre dir part
  have clean (z) (h : z ∈ xs ++ ys) : Clean t.heap z :=
    (ready z h).mono fun _ _ lk => (swapSplit split).read lk
  refine ⟨t,go,split,sz,clean,queue,out.small,?_⟩
  filter_upwards [left,right] with τ l r
  obtain ⟨f,ok⟩ := queue
  exact ⟨l.certified,r.certified,clean,⟨f,phy,ok⟩,out.schedule,out.small⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
