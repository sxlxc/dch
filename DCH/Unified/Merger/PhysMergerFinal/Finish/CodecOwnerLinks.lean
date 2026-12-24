module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMeeting
import Mathlib.Tactic

/-! The links flanking a crossing do not depend on where the two hull contacts now lie. -/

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
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open SpineCore.Init SpineCore.Init.Cross

include w
theorem Repaired.owner_links {end_ : Heap} (retained : CarriesOwners x h end_) :
    ∀ᶠ τ in levels, ∀ {C : Columns}, OwnerLinks τ (painted τ I K) x h C →
      OwnerLinks τ (painted τ J G) (Codec.candidate x y ll rr stream) end_ C := by
  have inside := w.prepared.inside
  obtain ⟨_,_,_,live,_⟩ := inside.layout.physical
  have fixed : ∀ᶠ τ in levels, ∀ o ∈ DisjointCoreFront.owners x,
      Preserved o τ (painted τ I K) (painted τ J G) :=
    (eventually_all_finite (DisjointCoreFront.owners x).finite_toSet).mpr fun _ m => w.preserved m
  filter_upwards [fixed,w.all_edges,Seek.nested inside.call.pivot.2.2.2 G,
    SpineBack.models inside.layout.logical] with τ kept now small model
  intro C old z' mz' o' own
  have both : (Codec.candidate x y ll rr stream).both = x.both.map (revise ll rr) := by
    rw [Data.both,Data.both,List.map_append]
    rfl
  rw [both] at mz'
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mz'
  change z.owner.map (reowner ll rr) = some o' at own
  obtain ⟨o,oldown,rfl⟩ := Option.map_eq_some_iff.mp own
  have mo : o ∈ DisjointCoreFront.owners x := List.mem_filterMap.mpr ⟨_,mz,oldown⟩
  obtain ⟨e,el,er,within,pre,post,eq,left,right,row,rd,lo,hi⟩ := old z mz o oldown
  obtain ⟨u,desc⟩ := model.describe mo
  obtain rfl := Seek.owner_crossing_unique model live.graph mo u desc el er (Ioo_subset_Icc_self within)
  obtain ⟨l,r,span⟩ := (kept _ mo).meeting desc (w.polarity mo)
    (reowner_sources _ _ _ false) (reowner_sources _ _ _ true) (now _ mo).1 small
  obtain ⟨new_,read,one,two⟩ := retained _ mo _ rd
  rw [candidate_spine,w.polarity mo,reowner_addr]
  simp only [candidate_plain]
  exact ⟨_,l,r,span,pre,post,eq,left,right,new_,read,one.trans lo,two.trans hi⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
