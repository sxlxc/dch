module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Recovery
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Columns
import Mathlib.Tactic

/-! The defining points of every retained shortcut keep their original
polarity, even after their locators have been removed from the live lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open CertRefine.PerturbBridge (wrap)
open DCH.JoinDelete.Physical (Directory)
open Stamp (FreshArchive GuardedArchive)
variable {x y : Data} {r k : ℕ} {d : Directory} {e : Bool} {q : TaggedPoint}

theorem source_side (m : q ∈ source I K e) : Columns.side q = e := by
  cases e <;> simp [source,wrap] at m <;>
    rcases m with rfl|rfl|⟨v,w,_,rfl⟩|rfl|rfl <;>
    first | rfl | by_cases h : (v,w) ∈ K <;> simp [Columns.side,real,h]

def TaggedCuts (x : Data) :=
  ∀ d, ∀ c ∈ x.cuts d, Columns.side c.left.point = d ∧ Columns.side c.right.point = d

theorem TaggedCuts.of_chords (logic : Logical x I K u) (chords : ∀ d, Chords x d) :
    TaggedCuts x := by
  intro d c mc
  have tags := chords d c mc
  rw [logic.sources] at tags
  exact ⟨source_side tags.1,source_side tags.2⟩

theorem TaggedCuts.transfer (info : TaggedCuts x) (old : HistoricalLayout x r I K u h)
    (now : HistoricalLayout y r I K u h) : TaggedCuts y := by
  intro e c mc
  obtain ⟨v,mv,west,east⟩ := old.cut_fields now mc
  rw [←west,←east]
  exact info e v mv

def From (y z : Data) (J : Inputs) (G : Finset Point) :=
  ∀ d, ∀ c ∈ z.cuts d,
    (c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d) ∨
    ∃ v ∈ y.cuts d, c.left.point = v.left.point ∧ c.right.point = v.right.point

theorem TaggedCuts.renew (info : TaggedCuts w.x) (from_ : From w.data y J G) : TaggedCuts y := by
  intro e c mc
  rcases from_ _ _ mc with fresh|⟨v,mv,west,east⟩
  · exact ⟨source_side fresh.1,source_side fresh.2⟩
  obtain ⟨a,ma,_,left,right⟩ := w.post.model.cuts _ _ mv
  rw [west,east,left,right]
  exact info e a (CutList.retained_mem.mp ma).1

/-- Uniform treatment of a physical archive that may have a nontrivial
joined splitter. Only those colors demanded by its guards are required. -/
def UniversalGuarded (x : Data) (I : Inputs) (K : Finset Point) :=
  ∀ ⦃r u h y⦄, HistoricalLayout x r I K u h → HistoricalLayout y r I K u h →
    GuardedArchive y I K

theorem universal_guarded_of_fresh (fresh : FreshArchive x) : UniversalGuarded x I K := by
  intro _ _ _ _ old lay
  exact Stamp.FreshArchive.transport fresh
    ⟨old.physical,old.header⟩ ⟨lay.physical,lay.header⟩

/-- The charged graph is fixed by the invocation of the front routine. -/
abbrev Guarded (x : Data) (I : Inputs) (K : Finset Point) := GuardedArchive x I K

theorem guarded_of_fresh (fresh : FreshArchive x) : Guarded x I K := fresh.guards

def certified : Invariant :=
  ⟨fun x I K => TaggedCuts x ∧ UniversalGuarded x I K,
    fun logical chords fresh _ _ _ _ => ⟨.of_chords logical chords,universal_guarded_of_fresh fresh⟩,ordinary⟩

theorem input (w : Work root I J K G u b flip p xs h f s out)
    (ready : StrongReady certified d root I K u k h) :
    TaggedCuts w.x ∧ GuardedArchive w.x I K := by
  obtain ⟨x,old,_,tags,guards⟩ := ready.layout
  have now := before_input w ready.rep
  exact ⟨TaggedCuts.transfer tags old now,guards old now⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
