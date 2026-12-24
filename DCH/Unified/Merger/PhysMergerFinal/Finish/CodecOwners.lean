module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecInstall
import Mathlib.Tactic

/-! Every replacement starts from one of the two distinct damaged bridge owners. All other records are fixed. -/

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


theorem amend_sources (r : Option Refit) (o : OwnerRec) (d : Bool) :
    (amend r o).src d = o.src d := by
  cases r with
  | none => rfl
  | some z => by_cases h : o = z.old <;> simp [amend,h,Refit.result,reassigned,OwnerRec.src]

theorem reowner_sources (l r : Option Refit) (o : OwnerRec) (d : Bool) :
    (reowner l r o).src d = o.src d :=
  (amend_sources ..).trans (amend_sources ..)

theorem owners_candidate :
    DisjointCoreFront.owners (candidate x y ll rr stream) =
      (DisjointCoreFront.owners x).map (reowner ll rr) := by
  simp [DisjointCoreFront.owners,Data.both,candidate,List.filterMap_map,List.map_filterMap,
    Function.comp_def,revise]

variable {reg : Fin WSlate → Word}

theorem Planned.relocate (plan : Planned x y J G v d reg k done_ ll)
    (m : o ∈ DisjointCoreFront.owners x) (key : o.dst d = v) :
    ∃ l r src dst item, Quartet y o l r ∧ Hit y o l r src dst J G item ∧
      amend ll o = reassigned o src dst := by
  have used : o ∈ byContact x v d := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,key⟩
  cases ll with
  | none => rw [plan.2.1] at used; exact absurd used (Finset.notMem_empty _)
  | some z =>
    obtain ⟨hit,l,r,item,_,_,four,found,_⟩ := plan.2.2
    rw [hit,Finset.mem_singleton] at used
    subst o
    exact ⟨l,r,z.l,z.r,item,four,found,by simp [amend,Refit.result]⟩

theorem Planned.ignore {q : OwnerRec} (plan : Planned x y J G v d reg k done_ ll)
    (lay : HistoricalLayout x root I K u h) (m : o ∈ DisjointCoreFront.owners x)
    (off : o.dst d ≠ v) (eq : q.addr = o.addr) : amend ll q = q := by
  cases ll with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,live,_⟩ := lay.physical
    have old : z.old ∈ byContact x v d := by rw [plan.2.2.1];simp
    obtain ⟨mz,hit⟩ := Finset.mem_filter.mp old
    have ne : q ≠ z.old := by
      intro same
      have e := owner_injective live.graph lay.logical m (List.mem_toFinset.mp mz)
        (eq.symm.trans (congrArg OwnerRec.addr same))
      exact off (e.symm ▸ hit)
    simp [amend,ne]

include w
theorem Repaired.prepared : Prepared root I J K G u b p pkt h g x y a lo hi vs done_ := by
  obtain ⟨_,phase,_⟩ := w.prior
  exact phase.ready

theorem Repaired.owners (m : o ∈ DisjointCoreFront.owners x) :
    (o.left ≠ a.pivot ∧ o.right ≠ a.pivot ∧ reowner ll rr o = o) ∨
      (o ∈ incidentOwners x a.pivot ∧ ∃ l r src dst item,
        Quartet y o l r ∧ Hit y o l r src dst J G item ∧
        reowner ll rr o = reassigned o src dst) := by
  obtain ⟨_,phase,left,right⟩ := w.prior
  have lay := phase.ready.inside.layout
  unfold reowner
  by_cases west : o.left = a.pivot
  · obtain ⟨_,_,_,live,_⟩ := lay.physical
    obtain ⟨_,pad,cert,_⟩ := lay.logical.geometry.exists
    have east : o.right ≠ a.pivot := by
      intro e
      have lt := (owner_span live.graph cert.bare pad.legal m).1.2.2.1
      rw [west,e] at lt
      exact lt.false
    rw [right.ignore lay m east (amend_addr ..)]
    exact .inr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,west⟩),
      left.relocate m west⟩
  rw [left.ignore lay m west rfl]
  by_cases east : o.right = a.pivot
  · exact .inr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,east⟩),
      right.relocate m east⟩
  exact .inl ⟨west,east,right.ignore lay m east rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
