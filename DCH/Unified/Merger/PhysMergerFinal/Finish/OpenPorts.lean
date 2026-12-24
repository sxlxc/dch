module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.InwardPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Boundary
open Overlay Historical Exchange Set
open DCH.Merger.Physical.PaperReplace.EqualityIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns} {tab : CandidateTable V}
  {w : History.Guarded τ S V T H L ss us view l r own}


local notation "prev" => storedRows (UpperChain V) rfl
local notation "Y" => EdgeEquality V S L
local notation "C" => PointCertificate V S L

def Starts (w : History.Guarded τ S V T H L ss us view l r own) (c : Columns) (z : SiteData) :=
  z ∈ us ∧ c.hi z = w.faces.p.point.1 ∧ z.hi.kind = .equality ∧ z.hi.vertex.eval τ = l ∧
    z.lo.kind = .established

def Stops (w : History.Guarded τ S V T H L ss us view l r own) (c : Columns) (z : SiteData) :=
  z ∈ us ∧ c.lo z = w.faces.q.point.1 ∧ z.lo.kind = .equality ∧ z.lo.vertex.eval τ = r ∧
    z.hi.kind = .established

theorem west_open {a b : Y} {p : C}
    {before : HeldSites prev (.equality a) (.equality b)}
    {head : HeldSites prev (.equality a) (.selected p)}
    {old : Archived prev (.selected p) (.equality b)}
    (bw : Reflects τ V S L us c) (occ : ⟨a,b,before⟩ ∈ w.pair.back.blocks)
    (key : b.point = w.faces.p.point) (hit : west w = true)
    (piece : before.LastOpen head old) : ∃ z, Starts w c z := by
  obtain ⟨arc,repr,_⟩ := piece
  have row : (⟨.selected p,.equality b,.payload arc⟩ : Exchange.Record prev S L) ∈
      stored before := by
    rw [repr,stored_append]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  obtain ⟨z,m,lo,hi⟩ := corresponds occ row
  have col := (bw _ m _ _ lo hi).2
  exact ⟨z,m,col.trans (congrArg Prod.fst key),hi.1,hi.2.1.trans (on_left b key hit).1,lo.1⟩

theorem east_open {a b : Y} {p : C}
    {before : HeldSites prev (.equality a) (.equality b)}
    {tail : HeldSites prev (.selected p) (.equality b)}
    {old : Archived prev (.equality a) (.selected p)}
    (bw : Reflects τ V S L us c) (occ : ⟨a,b,before⟩ ∈ w.pair.back.blocks)
    (key : a.point = w.faces.q.point) (hit : east w = true)
    (piece : before.FirstOpen tail old) : ∃ z, Stops w c z := by
  obtain ⟨arc,repr,_⟩ := piece
  have row : (⟨.equality a,.selected p,.payload arc⟩ : Exchange.Record prev S L) ∈
      stored before := by
    rw [repr]
    exact List.mem_cons_self
  obtain ⟨z,m,lo,hi⟩ := corresponds occ row
  have col := (bw _ m _ _ lo hi).1
  exact ⟨z,m,col.trans (congrArg Prod.fst key),lo.1,lo.2.1.trans (on_right a key hit).2,hi.1⟩

theorem partner' {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (rows : List.Forall₂ R as bs) {y : β} (found : y ∈ bs) : ∃ x, R x y := by
  induction rows with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp found with rfl|m
    · exact ⟨_,h⟩
    exact ih m

theorem west_of_hit (bw : Reflects τ V S L us c) (m : z ∈ us) (col : c.hi z = w.faces.p.point.1)
    (eq : z.hi.kind = .equality) (same : z.hi.vertex.eval τ = l) : west w = true := by
  obtain ⟨i,h⟩ := partner' w.pair.opposite m
  have e := (bw z m _ _ h.low h.high).2.symm.trans col
  have t := h.high
  apply west_eq.mpr
  rw [←e,←same]
  generalize i.hi = d at t ⊢
  cases d <;> simp [BoundRec.matches,eq] at t
  rw [t.1]
  exact EdgeEquality.column _ |>.1

theorem east_of_hit (bw : Reflects τ V S L us c) (m : z ∈ us) (col : c.lo z = w.faces.q.point.1)
    (eq : z.lo.kind = .equality) (same : z.lo.vertex.eval τ = r) : east w = true := by
  obtain ⟨i,h⟩ := partner' w.pair.opposite m
  have e := (bw z m _ _ h.low h.high).1.symm.trans col
  have t := h.low
  apply east_eq.mpr
  rw [←e,←same]
  generalize i.lo = d at t ⊢
  cases d <;> simp [BoundRec.matches,eq] at t
  rw [t.1]
  exact EdgeEquality.column _ |>.2

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
