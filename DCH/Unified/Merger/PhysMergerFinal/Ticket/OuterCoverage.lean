module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.ScanOuter
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Identify
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Retarget
import Mathlib.Tactic

/-! A surviving divider produces an event headed by the two old source nodes, even after retargeting. -/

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

variable {div : Heap}
private theorem unique_locator {lane : List Loc} {τ : Params} {S : Finset Point}
    {a b : Loc} (chain : ChainAt lane τ S) (ma : a ∈ lane) (mb : b ∈ lane)
    (same : a.eval τ = b.eval τ) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mb
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((chain.lt hi hj lt).ne (congrArg Prod.fst same)).elim
  · rfl
  exact ((chain.lt hj hi gt).ne (congrArg Prod.fst same.symm)).elim



theorem found_unique {q' : Exact.Query} (ctx : Stage2Input τ (frontSource w.post))
    (outer : Outer w τ east e) (src₁ : Found w τ east e q) (src₂ : Found w τ east e q') : q = q' := by
  obtain ⟨m,same,_⟩ := outer.2
  have seen (x : Exact.Query) (ok : Found w τ east e x) :
      (x.c.eval τ,x.d.eval τ) = (m.l,m.r) := by
    have seg := Exterior.segment_column ok.facing.2.2.1.le ok.along
    rw [←same] at seg
    exact event_edge_unique upperVertex_x_injective ok.facing m.edge .finite
      ⟨lt_of_le_of_ne seg.1 (m.no_vertex ok.facing.1),
       lt_of_le_of_ne seg.2 (m.no_vertex ok.facing.2.1).symm⟩ m.column
  obtain ⟨c,d⟩ := Prod.mk.inj ((seen q src₁).trans (seen q' src₂).symm)
  have one := unique_locator (ctx.chains _) src₁.first.1 src₂.first.1 (src₁.left.trans src₂.left.symm)
  have two := unique_locator (ctx.chains _) src₁.first.2 src₂.first.2 (src₁.right.trans src₂.right.symm)
  have three := unique_locator (ctx.chains _) src₁.second.1 src₂.second.1 c
  have four := unique_locator (ctx.chains _) src₁.second.2 src₂.second.2 d
  cases q;cases q'
  simp only [Exact.Query.mk.injEq];exact ⟨one,two,three,four⟩

def Serves (w : Work root I J K G u b flip p xs h f src out) (events : List Event) :=
  ∀ east o, Incident w east o →
    ∃ item ∈ events, item.row 0 = .ptr o.leftSrc.node ∧ item.row 1 = .ptr o.rightSrc.node

theorem left_stamp {m : Mark w τ} (st : marks.Forall₂ (Stamped w τ div) events) (mem : m ∈ marks) :
    ∃ item ∈ events, Stamped w τ div m item := by
  induction st with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨_,m,old⟩ := ih mem
    exact ⟨_,.tail _ m,old⟩

theorem serves (ctx : Stage2Input τ (frontSource w.post))
    {before after_ middle : List (Mark w τ)}
    (r : Fringe w τ true before) (l : Fringe w τ false after_)
    (hr : ∀ o, Incident w true o → OriginAt w τ true o before)
    (hl : ∀ o, Incident w false o → OriginAt w τ false o after_)
    (order : (before ++ middle ++ after_).Forall₂ (Stamped w τ div) events) :
    Serves w events := by
  intro d o ok
  obtain ⟨e,me,outer,q,hit,orig⟩ :
      ∃ e, (d,e) ∈ before ++ middle ++ after_ ∧ Outer w τ d e ∧
        ∃ q, Found w τ d e q ∧ Origin w d o q := by
    cases d
    · obtain ⟨e,q,m,a,b⟩ := hl o ok
      exact ⟨e,List.mem_append_right _ m,(l.2 _ m).2,_,a,b⟩
    obtain ⟨e,q,m,a,b⟩ := hr o ok
    exact ⟨e,List.mem_append_left _ (List.mem_append_left _ m),(r.2 _ m).2,_,a,b⟩
  obtain ⟨it,mem,y,other,row,_⟩ : ∃ it ∈ events, Stamped w τ div (d,e) it := by
    exact left_stamp order me
  cases found_unique ctx outer hit other
  change it.row = fields d q _ _ at row
  exact ⟨it,mem,by rw [row,←orig.first];rfl,by rw [row,←orig.last];rfl⟩

theorem Serves.retarget (a : Serves w events) (change : Event → Update.Query) :
    Serves w (events.map (Ticket.retarget change)) := by
  intro d o ok
  obtain ⟨item,m,l,r⟩ := a d o ok
  exact ⟨_,List.mem_map_of_mem m,l,r⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
