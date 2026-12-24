module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexMargin
import Mathlib.Tactic

/-! The projected records may use refreshed owner fields and locator tags. Segment arguments depend only on the physical address chains. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

open DisjointCoreCreate InitLane
open Incident (Route start Tour walk endSplit)
variable {x : Data} {v : Loc} {l t : Segment} {P : ℕ → Prop}

variable {plan : Plan} {tab : IncidentTable} {f : Heap}

def layout (x : Data) (tab : IncidentTable) : Layout :=
  ⟨fun v => (tab v).addr, fun i => decide (i ∈ (x.cuts false ++ x.cuts true).map Cut.addr),
    fun i => i ∈ (x.cuts false ++ x.cuts true).map Cut.addr ∨
      i ∈ x.all.map (fun v => (tab v).addr)⟩

theorem layout_full (x : Data) (tab : IncidentTable) : Full (layout x tab) x := by
  rintro i (m|m)
  · obtain ⟨c,mem,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp mem with n|n
    · exact ⟨false,.inr c,by simpa [HitBalance.slots] using n,rfl⟩
    exact ⟨true,.inr c,by simpa [HitBalance.slots] using n,rfl⟩
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp mem with n|n
  · exact ⟨false,.inl v,by simpa [HitBalance.slots] using n,rfl⟩
  exact ⟨true,.inl v,by simpa [HitBalance.slots] using n,rfl⟩

structure Refers (l : Segment) (ss : List SiteData) : Prop where
  addresses : ss.map SiteData.addr = l.fresh.map SiteData.addr
  sizes : (ss.map fun z => z.inner.length).sum = (l.fresh.map fun z => z.inner.length).sum

def select (l : Segment) (ss : List SiteData) := {l with fresh := ss}

theorem Refers.of_rows (a : ss.Forall₂ (fun z y => z.addr = y.addr ∧
    z.inner.length = y.inner.length) l.fresh) : Refers l ss := by
  constructor
  · generalize l.fresh = ys at *
    induction a with
    | nil => rfl
    | cons h _ ih => exact congrArg₂ List.cons h.1 ih
  apply congrArg List.sum
  generalize l.fresh = ys at *
  induction a with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.2 ih

theorem Refers.input (a : Refers l ss) : (select l ss).input = l.input := by
  have ends : (select l ss).ends = l.ends := by
    simp only [Segment.ends,select,Archive.firstId,a.addresses]
  have args : (select l ss).args = l.args := by
    simp only [Segment.args,select,Archive.top,Archive.firstId,a.addresses]
  rw [Segment.input,Segment.input,args,ends]

theorem Refers.slots (a : Refers l ss) :
    ss.length = l.fresh.length := by
  have count := congrArg List.length a.addresses
  simp only [List.length_map] at count
  exact count

theorem setup (ready : ∀ qs rs g, WithCuts plan qs rs g →
    ∃ (x : Data) (tab : IncidentTable) (lo hi : List SiteData) (keep : Bool → List SiteData),
      Refers plan.west lo ∧ Refers plan.east hi ∧ Bounded x ∧
      Survey (layout x tab) (Watch plan f) x g (select plan.west lo) (select plan.east hi) ∧
      Source (layout x tab) x g (select plan.west lo) (select plan.east hi) keep) :
    Setup plan f := by
  constructor
  intro qs rs g done
  obtain ⟨x,tab,lo,hi,keep,w,e,b,survey,src⟩ := ready qs rs g done
  refine ⟨_,_,_,?_,?_,survey.input src b (layout_full x tab)⟩
  · rw [siteArgs,w.input,e.input];rfl
  exact congrArg₂ (· + ·) w.slots e.slots

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
