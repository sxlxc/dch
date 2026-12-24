module

public import DCH.Merger.ReestablishAttachedMargin
import Mathlib.Tactic

/-! Join the repaired middle of a reverse streak to its two repaired
margins. The three event sets are disjoint by their actual pivot columns.
Consequently each input contributes its phase drop exactly once. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable V} {rows : CandidateTable T}
local notation "C" => PointCertificate V S K
local notation "N" => PointCertificate T S K
local notation "Old" => SiteEnd V S K
local notation "New" => SiteEnd T S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T D

def editedClaims (old new selected : Finset Point) (csp : ℕ) :=
  ∑ z∈selected∩V, ((phase V S old z).credit csp-(phase T S new z).credit csp)

theorem editedClaims_union (old new : Finset Point) (csp : ℕ) (A B : Finset Point) (dis : Disjoint A B) :
    editedClaims (S:=S) (V:=V) (T:=T) old new (A∪B) csp=editedClaims (S:=S) (V:=V) (T:=T) old new A csp+editedClaims (S:=S) (V:=V) (T:=T) old new B csp := by
  unfold editedClaims
  rw [Finset.union_inter_distrib_right,Finset.sum_union (dis.mono Finset.inter_subset_left Finset.inter_subset_left)]

structure StreakResult (a b : New) (rows : CandidateTable T) where
  ready : HeldSites rows a b
  work : ℕ
  selected : Finset Point
  kept : selected⊆ready.origins

theorem stitch_joined {v : SpliceView} {e f i j : Old} {e' f' : New} {p q : N} {Q : Finset C}
    (A : HeldSites tab e i) (B : HeldSites tab j f) (left : WingResult v false A e' (.selected p) rows Q) (right : WingResult v true B (.selected q) f' rows Q)
    (pcol : i.point=p.origin) (qcol : j.point=q.origin) (core : JoinedLog rows p q)
    (model : RoofSite T S D K p.origin.1 q.origin.1) (readWork : ℕ) (base : Finset Point → Finset Point → ℕ → ℕ)
    (paid : ∀ (forward new : Finset Point) (csp : ℕ), core.ready.origins⊆new → 37≤csp →
      readWork+core.work+core.ready.energy+(core.events.map (PhaseEvent.work W)).sum≤base forward new csp+
        editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new (PhaseEvent.selections core.events) csp) :
    ∃ s : StreakResult e' f' rows,
      s.ready=left.ready.append (core.ready.append right.ready) ∧ A.origins∪B.origins⊆s.ready.origins ∧
      s.work=left.work+right.work+readWork+core.work+((left.events++core.events++right.events).map (PhaseEvent.work W)).sum ∧
      ∀ (forward new : Finset Point) (csp : ℕ), s.ready.origins⊆new → 37≤csp →
        s.work+s.ready.energy≤A.energy+B.energy+base forward new csp+98+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new s.selected csp := by
  let ready := left.ready.append (core.ready.append right.ready)
  have origins : ready.origins=left.ready.origins∪(core.ready.origins∪right.ready.origins) := by simp only [ready,HeldSites.append_origins]
  have ls : left.ready.origins⊆ready.origins := origins ▸ Finset.subset_union_left
  have ms : core.ready.origins⊆ready.origins := origins ▸ Finset.subset_union_left.trans Finset.subset_union_right
  have rs : right.ready.origins⊆ready.origins := origins ▸ Finset.subset_union_right.trans Finset.subset_union_right
  let a := PhaseEvent.selections left.events
  let b := PhaseEvent.selections core.events
  let c := PhaseEvent.selections right.events
  have width : p.origin.1≤q.origin.1 := core.ready.order
  have lpos (x : Point) (m : x∈a) : x.1<p.origin.1 := (left.inside x m).2.trans_eq (congrArg Prod.fst pcol)
  have rpos (x : Point) (m : x∈c) : q.origin.1<x.1 := (congrArg Prod.fst qcol).symm.trans_lt (right.inside x m).1
  have range (x : Point) (m : x∈b) := (core.selected_origin model m).2.2
  have ab : Disjoint a b := Finset.disjoint_left.mpr (fun {_} am bm => (lpos _ am).asymm (range _ bm).1)
  have ac : Disjoint a c := Finset.disjoint_left.mpr (fun {_} am cm => (lpos _ am).not_ge (width.trans (rpos _ cm).le))
  have bc : Disjoint b c := Finset.disjoint_left.mpr (fun {_} bm cm => (range _ bm).2.asymm (rpos _ cm))
  let selected := (a∪b)∪c
  have held : selected⊆ready.origins := Finset.union_subset (Finset.union_subset (left.kept.trans ls) (core.kept.trans ms)) (right.kept.trans rs)
  let work := left.work+right.work+readWork+core.work+((left.events++core.events++right.events).map (PhaseEvent.work W)).sum
  let result : StreakResult e' f' rows := ⟨ready,work,selected,held⟩
  refine ⟨result,rfl,Finset.union_subset (left.retained.trans ls) (right.retained.trans rs),rfl,?_⟩
  intro forward new csp keep large
  have lw := left.paid new csp (ls.trans keep) large
  have rw_ := right.paid new csp (rs.trans keep) large
  have cw := paid forward new csp (ms.trans keep) large
  change work+ready.energy≤_+editedClaims (S:=S) (V:=V) (T:=T) _ new selected csp
  dsimp only [work,ready,selected]
  rw [editedClaims_union _ _ _ _ _ (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),editedClaims_union _ _ _ _ _ ab]
  simp only [List.map_append,List.sum_append,HeldSites.append_energy]
  change left.work+left.ready.energy+_≤A.energy+49+editedClaims (S:=S) (V:=V) (T:=T) _ new a csp at lw
  change right.work+right.ready.energy+_≤B.energy+49+editedClaims (S:=S) (V:=V) (T:=T) _ new c csp at rw_
  dsimp only [b]
  omega

end DCH.Merger.Historical
