module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecFresh
import Mathlib.Tactic

/-! Extract the deep geometric forecasts from the logical representation, without running its slab search on the physical tape. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

theorem transfer (a : HistoricalLayout x root I K u h)
    (b : HistoricalLayout y root I K u h) (ends : TaggedCuts x) :
    TaggedCuts y := ends.transfer a b

structure Inside (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (pkt : List Point) (h g : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) : Prop where
  call : PerturbedEdit I K b p pkt J G flip
  buried : Buried lo a.pivot hi
  ends : TaggedCuts x
  packed : Compressed x h g
  slab : ∃ s owned ext rows l r,
    PostSlab root I J K G u b flip p pkt h ∅ s owned ext x a lo hi rows l r
  complete : Complete root h
  tips : ∀ d, HistoricalTips x I K d

theorem witness (rep : SpineCoreRep D root I K u k h)
    (lay : HistoricalLayout x root I K u h) (ends : TaggedCuts x) (history : ∀ d, HistoricalTips x I K d)
    (mask : Compressed x h g) (deep : Deep x (u p)) (edit : PerturbedEdit I K b p pkt J G flip) :
    ∃ y a lo hi, Inside root I J K G u b flip p pkt h g y a lo hi := by
  let s : State := ⟨fun i => if i = 2 then .ptr (u p) else .ptr root,h⟩
  have sp : Split s.heap h ∅ :=
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  obtain ⟨t,owned,ext,y,a,lo,hi,rows,l,r,_,post⟩ :=
    slabBody_runs rep edit sp rfl rfl
  have next : HistoricalLayout y root I K u h := ⟨post.full (.of_rep rep),post.logical,post.header⟩
  have now := transfer lay next ends
  have oldRows := of_layout lay ends
  have newRows := of_layout next now
  obtain ⟨pre,tail,lane⟩ := post.near.span
  refine ⟨y,a,lo,hi,edit,newRows.buried lane (by rw [post.pivot];exact oldRows.transport newRows deep),
    now,oldRows.reinterpret newRows mask,⟨t,owned,ext,rows,l,r,post⟩,.of_rep rep,?_⟩
  intro d
  apply (history d).renew ((next.logical.sources _).trans (lay.logical.sources _).symm)
  intro c mc q mq
  obtain ⟨z,mz,west,east⟩ := lay.cut_fields next mc
  exact .inr ⟨z,mz,by rwa [west,east]⟩

def undisturbed : Store R_win 10 := ⟨fun _ => .nil,∅⟩

theorem idle (c : Cut) : scrubCut undisturbed c = c := by
  have off (i) : ¬ selected undisturbed i := by
    rintro (⟨_,h⟩|m)
    · contradiction
    change Word.ptr i ∈ List.replicate 26 Word.nil at m
    simp at m
  have same : omitSite undisturbed = id := by
    funext o
    cases o <;> simp [omitSite,off]
  simp [scrubCut,omitHits,same]

namespace Inside
variable (w : Inside root I J K G u b flip p pkt h g x a lo hi)
include w

theorem layout : HistoricalLayout x root I K u h := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  exact ⟨post.full w.complete,post.logical,post.header⟩

theorem pointer : a.pivot.addr = u p := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  exact post.pivot

theorem plan : RowPlan x a lo hi b flip pkt J G := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  exact post.plan w.call

theorem forecast (pts : vs.map Loc.point = packet flip b pkt) :
    ∃ y, Forecast x y I J K G b flip a lo hi pkt (vs.map (assigned x lo a.pivot hi)) ∧
      y.cuts = x.cuts := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  obtain ⟨y,model,cuts⟩ := post.forecast w.call pts undisturbed
  refine ⟨y,model,?_⟩
  funext d
  rw [cuts,w.buried.obsolete]
  by_cases eq : d = b <;> simp [retainedCuts,eq,show scrubCut undisturbed = id from funext idle]

end Inside

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
