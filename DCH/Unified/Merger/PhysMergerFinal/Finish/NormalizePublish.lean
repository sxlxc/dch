module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSpace
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeWeave
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Cost
import Mathlib.Tactic

/-! Physical publication of the revised rows with unchanged archive order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open Start Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges
open Second.Direction (Keeps bit)

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {k : ℕ} {target : Refinement.RunMem} {elapsed : ℕ} {seed : CursorMem} {a : Enclosed w seed}

open Refinement (First rack arena active)
open GuardWindowBridge Schedule DisjointCoreBack
variable {events : List Event} {div : Heap} {pool : Finset Point}
variable {first : First a target elapsed τ}


variable {before : State} {sta edit : List SiteData} {cost : ℕ}

theorem publish_runs (change : PerturbedEdit I K b p xs J G flip)
    (tk : Shelf first s events div)
    (sw : Swept w τ (rack w events div) (bands first) (table w τ) s before k)
    (normal : Feeds before t g (rack w events div) sw.zs.reverse sw.edit sta edit cost)
    (stream : LocalSearch.Stream (Emit.eventHeap events) (paths w div) pool [] events)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G)) :
    ∃ y h, publish.Runs t y (publicationCost sw.zs.reverse sw.edit events) t.size ∧
      y.size + events.length = t.size + (Emit.collect events []).length ∧
      ∃ op : Opposite (K:=RevFamily w τ) (table w τ) (interiorBands (bands first)), ∃ fresh,
        Woven τ (roof w τ) op sta edit fresh ∧ Follows (Publish.order t) fresh ∧
        Publish.Published y h div (w.ext ∪ f₀) sta edit fresh
          (Emit.collect events []) (paths w div) pool [] I J K G xs := by
  obtain ⟨op,fresh,weave,follows⟩ := sw.woven (history first).repaired
  obtain ⟨rows,after_,line,_⟩ := woven weave follows normal.sta_change normal.edit_change
  have keep := Keeps.trans sw.keep (show Keeps before t from fun i _ => congrFun normal.saved_eq i)
  have ord : Publish.order t = Publish.order before := by simp only [Publish.order,normal.saved_eq]
  rw [←ord] at line
  have ready : Publish.Ready (cleared t) g div (w.ext ∪ f₀) I J K G op
      sta edit rows ∅ (paths w div) ∅ [] pool [] events :=
    ⟨cleared.retained normal.left,debris tk keep stream geo,after_.1,by rw [cleared.order];exact line⟩
  obtain ⟨y,h,go,pub,_,sz⟩ := ready.publish change (cleared.closed normal.right)
  have run := Routine.seq_runs (port 27) (clearLists_runs t) go
  have eq : finalCost sta edit ∅ events = finalCost sw.zs.reverse sw.edit ∅ events := by
    rw [finalCost,finalCost,normal.sta_change.length_eq,normal.edit_change.length_eq]
  exact ⟨y,h,run.mono (by unfold publicationCost;rw [eq];omega) (max_le le_rfl le_rfl),
    by simpa [Reverse.cleared,Store.size,Store.put] using sz,op,rows,after_,line,pub⟩

def limit (size extra frame : ℕ) := size + extra + 2*(size + extra - frame)

theorem room_bound {extra : ℕ}
    (sw : Swept w τ (rack w events div) (bands first) (table w τ) s before k)
    (sz : before.size ≤ s.size + extra) :
    before.size + room sw.zs.reverse + room sw.edit ≤ limit s.size extra f₀.keys.card := by
  have inside : f₀.keys ⊆ (rack w events div).keys := by
    intro i m
    rw [Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr
      (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp m))))))
  have := Finset.card_le_card inside
  have := space sw.feed sw.closed
  unfold limit
  omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
