module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Shelf
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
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

def clearLists : Machine :=
  .seq (port 27) (rClear (slot (cell 29))) (rClear (slot (cell 33)))

def publish : Machine := .seq (port 27) clearLists Publish.program

def finish (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) (program b) (publish.bank (R_win+R_tp))

def cleared (t : State) := (t.put (slot (cell 29)) .nil).put (slot (cell 33)) .nil

theorem clearLists_runs (t : State) : clearLists.Runs t (cleared t) 3 t.size :=
  (Routine.seq_runs (port 27) (rClear_runs t _) (rClear_runs _ _)).mono le_rfl
    (max_le le_rfl le_rfl)

theorem cleared.saved (t : State) (i : Fin R_core) (l : i.val ≠ (cell 29).val)
    (r : i.val ≠ (cell 33).val) : saved (cleared t) i = saved t i := by
  simp only [cleared,reg_saved,Store.put,Function.update_of_ne (slots_ne l),
    Function.update_of_ne (slots_ne r)]

theorem cleared.order (t : State) : Publish.order (cleared t) = Publish.order t := by
  rw [Publish.order,Publish.order,cleared.saved _ _ (by decide) (by decide),
    cleared.saved _ _ (by decide) (by decide)]

theorem cleared.closed (closed : ClosedFeed base t ys) : ClosedFeed base (cleared t) ys := by
  refine ⟨?_,(cleared.saved _ _ (by decide) (by decide)).trans closed.empty,
    (cleared.saved _ _ (by decide) (by decide)).trans closed.head,closed.stack,closed.distinct,
    closed.rows⟩
  simp only [cleared,Store.put,Function.update_of_ne (by decide : port 0 ≠ slot (cell 29)),
    Function.update_of_ne (by decide : port 0 ≠ slot (cell 33)),closed.cursor]

theorem cleared.retained (kept : Publish.Retained t base h ys) :
    Publish.Retained (cleared t) base (∅ ∪ h) ys := by
  rw [Finmap.empty_union]
  exact ⟨(cleared.saved _ _ (by decide) (by decide)).trans kept.head,kept.stack,
    kept.distinct,kept.rows⟩

abbrev paths (w : Work root I J K G u b flip p xs h₀ f₀ src out) (div : Heap) :=
  div ∪ (w.ext ∪ f₀)

theorem debris (tk : Shelf first s events div) (keep : Keeps s t)
    (stream : LocalSearch.Stream (Emit.eventHeap events) (paths w div) pool [] events)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G)) :
    Debris (cleared t) ∅ div (w.ext ∪ f₀) (paths w div) ∅ [] pool [] events I J K G := by
  refine ⟨tk.split,tk.keys,TieBookWrapper.emptySep _,tk.storage.sep,?_,
    (cleared.saved _ _ (by decide) (by decide)).trans ((keep _ (.inl rfl)).trans tk.head),
    stream,tk.log.unique,geo,?_,?_,fun _ _ h => Finmap.notMem_empty h,fun _ _ lk => lk,TieBookWrapper.emptySep _⟩
  · have eq : saved (cleared t) (cell 29) = .nil := by
      simp only [cleared,reg_saved,Store.put,Function.update_self,Function.update_of_ne
        (slots_ne (by decide : (cell 29).val ≠ (cell 33).val))]
    rw [eq]
    exact .nil
  · exact ⟨Function.update_self ..,by simp,by simp,by simp⟩
  intro i r lk
  simp at lk

def publicationCost (sta edit : List SiteData) (events : List Event) :=
  15 + finalCost sta edit ∅ events

set_option maxHeartbeats 750000 in
theorem publish_runs (change : PerturbedEdit I K b p xs J G flip)
    (tk : Shelf first s events div)
    (sw : Swept w τ (rack w events div) (bands first) (table w τ) s t k)
    (stream : LocalSearch.Stream (Emit.eventHeap events) (paths w div) pool [] events)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G)) :
    ∃ y h, publish.Runs t y (publicationCost sw.zs.reverse sw.edit events) t.size ∧
      y.size + events.length = t.size + (Emit.collect events []).length ∧
      ∃ op : Opposite (K:=RevFamily w τ) (table w τ) (interiorBands (bands first)), ∃ fresh,
        Woven τ (roof w τ) op sw.zs.reverse sw.edit fresh ∧ Follows (Publish.order t) fresh ∧
        Publish.Published y h div (w.ext ∪ f₀) sw.zs.reverse sw.edit fresh
          (Emit.collect events []) (paths w div) pool [] I J K G xs := by
  obtain ⟨op,fresh,weave,follows⟩ := sw.woven (history first).repaired
  have ready : Publish.Ready (cleared t) sw.frame div (w.ext ∪ f₀) I J K G op
      sw.zs.reverse sw.edit fresh ∅ (paths w div) ∅ [] pool [] events :=
    ⟨cleared.retained sw.feed,debris tk sw.keep stream geo,weave.1,by rw [cleared.order];exact follows⟩
  obtain ⟨y,h,go,pub,_,sz⟩ := ready.publish change (cleared.closed sw.closed)
  have run := Routine.seq_runs (port 27) (clearLists_runs t) go
  exact ⟨y,h,run.mono (by unfold publicationCost;omega) (max_le le_rfl le_rfl),
    by simpa [cleared,Store.size,Store.put] using sz,op,fresh,weave,follows,pub⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
