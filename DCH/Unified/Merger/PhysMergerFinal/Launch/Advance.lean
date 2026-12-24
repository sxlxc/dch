module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Progress
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Process
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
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

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}

def later (r : Report) (v : State) : Report := ⟨r.reg,v.heap⟩

theorem Progress.active (start : Progress a (n+1) r post) (at_ : w.sites[n]? = some z)
    (mem : z ∈ stream false w.hist) (hp : s.heap = r.heap) :
    Active a s (w.sites.take n) z post := by
  constructor
  · rw [hp,←current_rows at_];exact start.work
  rw [hp]
  exact (start.pending z (by simp [(expose at_).1])).1 mem

variable {k : ℕ} {o : Option SiteData}

theorem Progress.advance (start : Progress a (n+1) r post) (at_ : w.sites[n]? = some z)
    (mem : z ∈ stream false w.hist) (hp : s.heap = r.heap)
    (res : Processed a (w.sites.take n) z post s v k o) :
    Progress a n (later r v) (o.toList ++ post) := by
  have shape : live w (n+1) post = w.sites.take n ++ z::post := current_rows at_
  have same : live w n (o.toList ++ post) = w.sites.take n ++ o.toList ++ post :=
    (List.append_assoc ..).symm
  have work := start.work
  have frame := start.frame
  rw [shape] at work frame
  have edit := res.others
  rw [hp] at edit
  have domainEq := res.domain
  rw [hp] at domainEq
  obtain ⟨before,after_,_⟩ := expose at_
  refine ⟨start.book.preserve rfl,?_,?_,?_,?_⟩
  · rw [same];exact res.working
  · rw [same];exact frame.advance edit domainEq
  · intro y hy
    have src := start.pending y (by rw [before];exact List.mem_append_left _ hy)
    exact src.transfer edit (List.mem_append_left _ hy) (apart work (List.mem_append_left _ hy))
  rw [after_]
  refine .forward mem res.fate res.payload res.same (start.done.transfer edit ?_)
  intro y hy
  exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hy),apart work (List.mem_append_right _ hy)⟩

def Charge (w : Work root I J K G u b flip p xs h f src out) (k rate : ℕ)
    (prev next : List SiteData) :=
  ∀ᶠ τ in levels, ∀ old new csp, k + archiveReserve next ≤
    archiveReserve prev + rate * (1 + xs.length + drop w τ old new csp)

theorem Charge.add {j c e : ℕ} (one : Charge w k c prev rows) (two : Charge w j e rows next) :
    Charge w (k+1+j) (c+1+e) prev next := by
  filter_upwards [one,two] with τ left right
  intro old new csp
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  have := left old new csp
  have := right old new csp
  omega

theorem Paid.charge {rate : ℕ} (paid : Paid w k rate) (same : next = rows) :
    Charge w k rate rows next := by
  subst next
  filter_upwards [paid] with τ ok
  intro old new csp
  rw [Nat.add_comm k]
  exact Nat.add_le_add_left (ok old new csp) _

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
