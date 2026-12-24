module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Witness
import Mathlib.Tactic

/-! A contact surviving on either side has the original search direction and its two current physical edges. -/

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

open SpineFront SpineCore

def Adequate (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ (bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))),
    Second.Repaired bands → Stage2Input τ (frontSource w.post) →
    ∀ east o, Incident w east o →
      ∃ (e : EventAt w τ) (q : Exact.Query), Outer w τ east e ∧ Found w τ east e q ∧ Origin w east o q

theorem adequate (w : Work root I J K G u b flip p xs h f src out) :
    ∀ᶠ τ in levels, Adequate w τ := by
  obtain ⟨_,_,post⟩ := w.post.slab
  filter_upwards [post.logical.geometry,Seek.nested post.logical.legal K] with τ past n
  intro bands rep ctx d o incident
  obtain ⟨l,r,old,now⟩ := incident.pairs
  obtain ⟨s,m,own⟩ := List.mem_filterMap.mp incident.mem
  have canon := past.2.1.sources s m _ own
  obtain ⟨q,w₀,e₀,h₀,h₁,ord⟩ := incident_column canon n old
    (fun d => (past.2.1.directions d).source.trans (past.1.legal.side_canonical d))
  have side := incident.side canon
  have off := incident.distance old past.1 past.2.1 w₀.1 e₀.2
  obtain ⟨left,right⟩ := now
  cases d
  · simp only [side,Bool.false_eq_true,↓reduceIte,Bool.not_not] at left right
    have names : Origin w false o ⟨o.leftSrc,l,r,o.rightSrc⟩ := ⟨rfl,rfl,left,right⟩
    obtain ⟨e,ext,found⟩ := witness_at rep ctx off names w₀ e₀ h₀ h₁ ord
    exact ⟨e,_,ext,found,names⟩
  rw [side,ite_eq_left rfl] at left right
  have names : Origin w true o ⟨r,o.rightSrc,o.leftSrc,l⟩ := ⟨rfl,rfl,right,left⟩
  obtain ⟨e,ext,found⟩ := witness_at rep ctx off names e₀ w₀ h₁ h₀ ord
  exact ⟨e,_,ext,found,names⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
