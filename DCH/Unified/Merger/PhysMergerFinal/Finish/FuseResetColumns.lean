module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetCache
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCoverage
import Mathlib.Tactic

/-! Retagging changes no cell boundary, even when the shortcut families change. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {A J : Inputs} {dst : Data} {lab : Relabeled x dst} {job : Job}
  {us : List Loc} {tab : IncidentTable} {A' B' : Heap} {zz : SiteData}
  {C D : SpineCore.Columns}

variable {t : Params} {high : Bool} {hdr : BoundRec} {N : Finset Shortcut}
theorem column_unique (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {u : SiteEnd S T H} {v : SiteEnd S T N} (a : hdr.matches t high u) (c : hdr.matches t high v) :
    u.point.1 = v.point.1 := by
  cases u <;> cases v
  case selected.selected =>
    exact congrArg Prod.fst (a.2.1.symm.trans c.2.1)
  case selected.equality => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.selected => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.equality e f =>
    obtain ⟨_,left,l,ml,al,onl⟩ := a
    obtain ⟨_,right,r,mr,ar,onr⟩ := c
    obtain rfl := Option.some.inj ((show hdr.line = some l from ml).symm.trans mr)
    have pair : (e.l,e.r) = (f.l,f.r) := by
      by_contra ne
      have eq := left.symm.trans right
      have x := e.edge.2.2.1
      have y := f.edge.2.2.1
      rcases edges_ordered upperVertex_x_injective e.edge f.edge ne with p|p <;>
        cases high <;> simp at eq <;> simp only [eq] at x p <;> linarith
    have s := (Compare.equality_x gp dis e al onl).2
    rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2] at s
    exact s.symm.trans (Compare.equality_x gp dis f ar onr).2

def SameColumns (r : Relabeled x dst) (C D : SpineCore.Columns) :=
  ∀ z ∈ spine x, D.lo (Incident.site r.tags z) = C.lo z ∧
    D.hi (Incident.site r.tags z) = C.hi z

theorem Relabeled.columns (r : Relabeled x dst)
    (old : Axis.Shape τ A x C) (new_ : Axis.Shape τ A dst D)
    (pairs : ∀ d, History.Paired τ A x d) (more : ∀ d, History.Paired τ A dst d) :
    SameColumns r C D := by
  intro z mz
  let d := !z.polarity
  let y := Incident.site r.tags z
  have eq : z.polarity = !d := by simp [d]
  have my : y ∈ SpineCore.spine dst := by rw [r.spine];exact List.mem_map_of_mem mz
  have prev : z ∈ History.plain x (!d) := by
    rw [←old.streams];exact List.mem_filter.mpr ⟨mz,beq_iff_eq.mpr eq⟩
  have now : y ∈ History.plain dst (!d) := by
    rw [←new_.streams];exact List.mem_filter.mpr ⟨my,beq_iff_eq.mpr eq⟩
  obtain ⟨P⟩ := pairs d
  obtain ⟨Q⟩ := more d
  obtain ⟨a,_,src⟩ := SpineCore.Seek.row_of P.ordinary prev
  obtain ⟨b,_,hit⟩ := SpineCore.Seek.row_of Q.ordinary now
  obtain ⟨l,u⟩ := old.bounds d _ prev _ _ src.low src.high
  obtain ⟨l',u'⟩ := new_.bounds d _ now _ _ hit.low hit.high

  refine ⟨l'.trans (Eq.trans ?_ l.symm),u'.trans (Eq.trans ?_ u.symm)⟩
  · exact column_unique P.strip.gp P.strip.dis hit.low
      (Border.Sequence.retag_match (links:=r.tags) src.low)
  exact column_unique P.strip.gp P.strip.dis hit.high
    (Border.Sequence.retag_match (links:=r.tags) src.high)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
