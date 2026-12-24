module

public import DCH.Merger.Machine.ReplaceStartBracket

/-! Each mixed public edge has one crossing in the sweep. A crossing
already encountered anywhere in the sweep rules out a horizontal gap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

namespace Matching
variable {I : Inputs} {xs : List Cell} {z : Tagged} {zs : List Tagged}

variable {t : Leads} {ms : List Match} {v w : Match} {g : Bool} {q : Point}

structure Schedule (I : Inputs) (t : Leads) (ms : List Match) : Prop where
  ok : I.Legal
  gp : GeneralPosition I.points
  ex : exclusive I
  many : ms≠[]
  all_ : (ms.map Match.tag).toFinset=I.eventSet
  once : (ms.map Match.tag).Nodup
  valid : ∀ v∈ms,v.Valid I t

theorem assemble (rows : t.Canonical I)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (nonempty : zs≠[]) (set : zs.toFinset=I.eventSet)
    (order : zs.Pairwise (fun a b => a.point.1<b.point.1))
    (fin : ∀ z∈zs,z.tag=.finite) :
    (t.merge zs).ret.map Match.tag=zs ∧ Schedule I t (t.merge zs).ret := by
  have hit (z) (m : z∈zs) := rows.matching ok gp ex
    (set ▸ List.mem_toFinset.mpr m : z∈I.eventSet) (fin z m)
  rw [t.output (order.imp (fun h => le_of_lt h))]
  have back : (zs.filterMap t.lookup).map Match.tag=zs := by
    clear order set nonempty fin
    induction zs with
    | nil => rfl
    | cons i is ih =>
      obtain ⟨m,e,rfl_,_⟩ := hit i List.mem_cons_self
      rw [List.filterMap_cons,e]
      exact congrArg₂ List.cons rfl_ (ih (fun v h => hit v (.tail _ h)))
  refine ⟨back,ok,gp,ex,fun e => nonempty (back.symm.trans (by rw [e];rfl)),
    by rw [back,set],by
      rw [back]
      change zs.Pairwise (·≠·)
      apply order.imp
      intro a b h e
      subst b
      exact lt_irrefl _ h,?_⟩
  intro v m
  obtain ⟨z,in_,e⟩ := List.mem_filterMap.mp m
  obtain ⟨u,f,_,valid⟩ := hit z in_
  exact (Option.some.inj (f.symm.trans e)) ▸ valid

theorem Match.Valid.partner (s : v.Valid I t) (ok : I.Legal)
    (gp : GeneralPosition I.points) (ex : exclusive I) : v.edge=RequestQueue.partner I v.tag := by
  have a := RequestQueue.partner_spec ok gp ex s.issued
  exact event_edge_unique upperVertex_x_injective s.assigned.1 a.1 v.tag.tag s.assigned.2.1 a.2.1

def Match.tip (v : Match) (g : Bool) := if g then v.bridge.1 else v.bridge.2

theorem Match.Valid.incident (s : v.Valid I t) (g : Bool) :
    v.tag∈finiteIncident I (v.tip g).point g :=
  Finset.mem_filter.mpr ⟨s.issued,s.finite,v.edge,s.assigned,by cases g <;> rfl⟩

theorem Schedule.unique (s : Schedule I t ms) (mv : v∈ms) (mw : w∈ms)
    (eq : (v.tip g).point=(w.tip g).point) : v=w := by
  have val := s.valid _ mv
  have tag := Finset.card_le_one.mp (finiteIncident_card s.ok s.gp s.ex _ g)
    _ (val.incident g) _ (eq ▸ (s.valid _ mw).incident g)
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ s.once)).mp s.once _ mv _ mw tag

theorem Schedule.cover (s : Schedule I t ms) {l r : Point}
    (adj : Adjacent (upperVertices I.points) l r)
    (mix : Mixed I.left.toFinset I.right.toFinset l r) :
    ∃v∈ms,v.bridge.1.point=l ∧ v.bridge.2.point=r := by
  have found (z : Tagged) (g : z.Genuine I.left.toFinset I.right.toFinset)
      (span : z.tag.InSpan l r z.point.1) : ∃v∈ms,v.bridge.1.point=l ∧ v.bridge.2.point=r := by
    have m := ((eventSet_spec s.ok s.gp s.ex).1 z).mpr g
    rw [←s.all_,List.mem_toFinset] at m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    have a := (s.valid _ mv).assigned
    exact ⟨v,mv,Prod.mk.inj (event_edge_unique upperVertex_x_injective a.1 adj v.tag.tag a.2.1 span)⟩
  obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil _ s.many
  have A := (s.valid _ mv).left
  have B := (s.valid _ mv).right
  rcases mix with h|h
  · rcases tag_cover s.gp s.ex adj h.1 h.2.2.1 with ⟨z,g,span⟩|⟨a,b,_,lo,hi,lt⟩
    · exact found z g span
    · exact False.elim ((A.span.2.trans_le (lo _ (upperVertices_subset _ A.adj.2.1))).not_ge
        ((lt.le.trans (hi _ (upperVertices_subset _ B.adj.1))).trans B.span.1.le))
  · have swap := (Finset.union_comm I.left.toFinset I.right.toFinset).symm
    rcases tag_cover (swap ▸ s.gp) s.ex.symm (swap ▸ adj) h.1 h.2.2.1 with
      ⟨z,g,span⟩|⟨a,b,_,lo,hi,lt⟩
    · exact found z (genuine_swap g) span
    · exact False.elim ((B.span.2.trans_le (lo _ (upperVertices_subset _ B.adj.2.1))).not_ge
        ((lt.le.trans (hi _ (upperVertices_subset _ A.adj.1))).trans A.span.1.le))

end Matching

end Startup

end DCH.Merger.Physical.PaperReplace
