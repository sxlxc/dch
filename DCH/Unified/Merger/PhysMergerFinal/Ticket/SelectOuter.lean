module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Outer
public import DCH.Unified.Merger.DisjointCore.OwnerExact
import Mathlib.Tactic

/-! Select the surviving incident dividers from the bounded owner journal by pointer comparisons. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open Refine (main packed Code Scratch)
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {words : Words} {init : Scratch} {marks : List (Mark w τ)}

def atEnd (east : Bool) (j : Fin 6) := Cost.slot j (if east then 0 else 1)

def Eligible (w : Words) (east : Bool) (j : Fin 6) :=
  w (Cost.slot j 3) ≠ w 4 ∧ w (atEnd east j) = w 1 ∧
    w (Cost.slot j 2) ≠ w 2 ∧ w (Cost.slot j 2) ≠ w 1 ∧
    w (Cost.slot j 3) ≠ w 1 ∧ w (Cost.slot j 3) ≠ w 3

theorem eligibility (rc : Recorded words w.x w.lo w.a.pivot w.hi) (j : Fin 6) (east : Bool) :
    Eligible words east j ↔ ∃ o, Incident w east o ∧ Encodes words j o := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,_,_,_,live,_⟩ := w.post.indices
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have uniq : (w.x.all.map Loc.node).Nodup := nd.2.1.1.2.1
  have test {v u : Loc} (m : v ∈ w.x.all) (n : u ∈ w.x.all) :
      v.node = u.node ↔ v = u := ⟨List.inj_on_of_nodup_map uniq m n,congrArg _⟩
  have pivot := inAll (anchor_lane post.near (show w.a.pivot ∈ [w.lo,w.a.pivot,w.hi] by simp))
  have lo := inAll (anchor_lane post.near (show w.lo ∈ [w.lo,w.a.pivot,w.hi] by simp))
  have hi := inAll (anchor_lane post.near (show w.hi ∈ [w.lo,w.a.pivot,w.hi] by simp))
  have check (o) (m : o ∈ DisjointCoreFront.owners w.x) (enc : Encodes words j o) :
      Eligible words east j ↔ Incident w east o := by
    obtain ⟨ml,mr,ma,mb⟩ := Placement.ownerEnds live.graph o m
    obtain ⟨l,r,s,t⟩ := enc
    obtain ⟨a,b,c,d⟩ := rc.nodes
    have end_ : words (atEnd east j) = .ptr (o.dst (!east)).node := by cases east; exact r;exact l
    have contact : o.dst (!east) ∈ w.x.all := by cases east;exact mr;exact ml
    simp only [Eligible,t,d,ne_eq,reduceCtorEq,not_false_eq_true,end_,a,b,c,s,Word.ptr.injEq,
      test contact pivot,test ma lo,test ma pivot,test mb pivot,test mb hi,true_and]
    constructor
    · rintro ⟨eq,aside⟩
      refine ⟨m,eq,?_⟩
      simp [crossingOwners,bySource,m,OwnerRec.src]
      tauto
    intro incident
    exact ⟨incident.vertex,incident.source.1.1,incident.source.1.2,incident.source.2⟩
  constructor
  · intro valid
    rcases rc.valid j with empty|⟨o,m,enc⟩
    · exact (valid.1 (empty.trans rc.nodes.zero.symm)).elim
    exact ⟨o,(check _ (owners_mem m) enc).mp valid,enc⟩
  rintro ⟨o,i,enc⟩
  exact (check _ i.mem enc).mpr i

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
