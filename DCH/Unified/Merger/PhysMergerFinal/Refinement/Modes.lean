module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Sight
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Queue
import Mathlib.Tactic

/-! The original index and saved contacts determine the exact list of reverse fragments attached to a repaired site. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}


inductive Mode
  | vacant
  | prior
  | retired
  | visit (west east : Bool)

def mode (r : Report) (tags : Roles) (i : Fin 24) : Mode :=
  if tags (pos false i) = .nil then
    if tags (pos true i) = .nil then .vacant else .prior
  else if flag r false i = .nil ∧ hit r false i = .nil then .retired
  else .visit (decide (flag r false i = .nil)) (decide (flag r true i = .nil))

def description {S T : Finset Point} {H : Finset Shortcut} : Parcel S T H → Mode
  | .reverse (some _) .. => .prior
  | .reverse none .. => .retired
  | .probe _ west east => .visit (decide (west ≠ [])) (decide (east ≠ []))

theorem stationary (a : Enclosed w t) (entry : w.sites[i.val]? = some z)
    (mem : z ∈ stream false w.hist) : roles b w.sites (pos false i) = .ptr z.addr := by
  have some := List.mem_of_getElem? entry
  simp only [roles,pos,Bool.false_eq_true,ite_false,Fin.addCases_left,entry,Seek.target,
    ite_eq_left ((a.seek_matches some).mpr mem)]

theorem previous (a : Enclosed w t) (entry : w.sites[i.val]? = some z)
    (mem : z ∈ stream true w.hist) (r : Report) : mode r (roles b w.sites) i = .prior := by
  have no : ¬ Seek.Matches b z :=
    fun h => Refresh.separate w ((a.seek_matches (List.mem_of_getElem? entry)).mp h) mem
  have yes : Seek.Matches (!b) z := by
    obtain ⟨side,l,h⟩ := Refresh.reverse_unused mem
    cases cl : z.closed
    · left; simp [SiteData.flags,cl,l,h,side,Candidate.openCode]
    right; simp [SiteData.flags,cl,l,h,side,Candidate.closedCode]
  have one : roles b w.sites (pos false i) = .nil := by
    simp only [roles,pos,Bool.false_eq_true,ite_false,Fin.addCases_left,entry,Seek.target,ite_eq_right no]
  have two : roles b w.sites (pos true i) = .ptr z.addr := by
    simp only [roles,pos,ite_true,Fin.addCases_right,entry,Seek.target,ite_eq_left yes]
  simp only [mode,one,two,ite_true,reduceCtorEq,ite_false]

theorem mode_of_entry (a : Enclosed w t) (book : Snapshot w t r) (read : Available a r τ)
    (entry : w.sites[i.val]? = some z) {tag : Bool} {band : Former w τ}
    {view : SpliceView} {L : Finset Shortcut} {plan : Packet w τ}
    (tagged : (tag,z) ∈ w.hist)
    (model : HistoricalRow τ view L band (tag,z))
    (origin : Origin w τ z plan) (fits : plan.Fits band.lo band.hi) :
    mode r (roles b w.sites) i = description plan := by
  cases plan with
  | reverse o lo hi =>
    cases lo <;> cases hi <;> cases o <;> simp only [Origin] at origin
    · obtain ⟨mem,_,_,lost⟩ := origin
      obtain ⟨nil,blank⟩ := erase book mem entry lost
      simp [mode,stationary a entry mem,nil,blank,description]
    exact previous a entry origin.2.1 r
  | probe j west east =>
    obtain ⟨mem,low,high⟩ := origin
    have tag_ : tag = false := by
      cases tag
      · rfl
      exact (Refresh.separate w mem (List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨tagged,by simp⟩,rfl⟩)).elim
    subst tag
    obtain ⟨l,u,rfl,lo,hi⟩ : ∃ l u : End w τ, band = .ordinary (.normal l u) ∧
        z.lo.matches τ false l ∧ z.hi.matches τ true u := by
      cases band with
      | ordinary v => cases v with
        | normal => exact ⟨_,_,rfl,model.1,model.2.1⟩
        | inverted => exact model.elim
      | reversed v w => cases v <;> cases w <;> exact model.elim
    obtain ⟨arc,recs⟩ := read i z entry mem l u lo hi
    obtain ⟨h,_,_,_,ok⟩ := fits
    obtain ⟨left,right⟩ := ok (sharpWindows _ _)
    have le : j.a.point.1 ∈ Icc l.point.1 u.point.1 :=
      ⟨left.span,h.1.le.trans right.span⟩
    have scan : ¬ (flag r false i = .nil ∧ hit r false i = .nil) :=
      fun lost => live_hit (c:=j.a) arc (recs false) lost.1 le lost.2
    have check := book.decisions z mem i entry
    rw [mode,stationary a entry mem,ite_eq_right (by simp),ite_eq_right scan,description]
    simp only [flag_iff (check false) low,flag_iff (check true) high]

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
