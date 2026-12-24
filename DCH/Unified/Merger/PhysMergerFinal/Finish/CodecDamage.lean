module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCross
import Mathlib.Tactic

/-! Only bridge contacts at the retired locator can require bridge repair. Every source vertex and its crossing edge survives. -/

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

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

namespace Inside
variable (w : Inside root I J K G u b flip p pkt h g x a lo hi)
include w

theorem sources (m : o ∈ DisjointCoreFront.owners x) :
    (o.leftSrc ≠ lo ∧ o.rightSrc ≠ a.pivot) ∧
    (o.leftSrc ≠ a.pivot ∧ o.rightSrc ≠ hi) := by
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
  obtain ⟨d,site⟩ : ∃ d, z ∈ x.archive d := by
    rcases List.mem_append.mp mz with hit|hit
    · exact ⟨false,hit⟩
    exact ⟨true,hit⟩
  obtain ⟨pre,tail,lane,_⟩ := w.plan.current
  obtain ⟨_,_,_,live,_⟩ := w.layout.physical
  have mp : a.pivot ∈ x.lane b := by simp [lane]
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr w.buried.marked)
  have old := live.graph.shortcut _ (inAll mp) i key
  rw [lane_side live.graph mp] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  obtain ⟨τ,pad,cert,_⟩ := w.layout.logical.geometry.exists
  have dir := cert.directions b
  obtain ⟨line,ev,mk⟩ := cut_eval dir mc
  have high {v : Loc} (mv : v ∈ x.lane b) (link : v.shortcut = some c.addr) :
      line.height (v.eval τ).1 < (v.eval τ).2 := by
    obtain ⟨_,eq,lt⟩ := (dir.owners _ mv _ mc).mp link
    obtain rfl := Option.some.inj (eq.symm.trans ev)
    exact lt
  have lh := high (v:=lo) (by simp [lane]) (w.buried.left.trans key)
  have ph := high mp key
  have rh := high (v:=hi) (by simp [lane]) (w.buried.right.trans key)
  have safe := (dir.active _ mk).2
  exact ⟨no_source pad cert site own safe lh ph ⟨pre,hi::tail,lane⟩,
    no_source pad cert site own safe ph rh ⟨pre++[lo],tail,by simp [lane]⟩⟩

theorem crossing : crossingOwners x lo a.pivot hi = ∅ := by
  ext o
  simp only [crossingOwners,bySource,Finset.mem_union,Finset.mem_filter,
    List.mem_toFinset,OwnerRec.src,Finset.notMem_empty,iff_false]
  intro m
  simp at m
  have hits : o ∈ DisjointCoreFront.owners x := by tauto
  have no := w.sources hits
  tauto

theorem exact_damage : damageOwners x lo a.pivot hi = incidentOwners x a.pivot := by
  rw [damageOwners,w.crossing,Finset.union_empty]

theorem damage (pick : Picks (SpineFront.bank (core s)) x lo a.pivot hi (t.reg (main 1))) :
    damaged (SpineFront.bank (core s)) = (incidentOwners x a.pivot).image OwnerRec.addr ∧
    (damaged (SpineFront.bank (core s))).card ≤ 2 := by
  rw [pick.exactOwners,w.exact_damage]
  exact ⟨rfl,Finset.card_image_le.trans (incidentOwners_card w.layout.logical _)⟩

end Inside

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
