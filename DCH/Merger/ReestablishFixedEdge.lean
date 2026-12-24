module

public import DCH.Merger.ReestablishEdgeReport
import Mathlib.Tactic

/-! If an inward equality remains on the new roof, the extra interval
between the old and the new contact has width zero. The same saved
boundary opening is extended to this precise equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex OracleArray
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S T G
local notation "C" => PointCertificate V S K
local notation "Rev" => EdgeEquality V S K
local notation "X" => EdgeEquality T S K
local notation "D" => discretize S K
local notation "U" => discretize T G

private theorem columns_same (A : List Point) (col : ℝ) : openColumns A col col=0 := by simp [openColumns]

private theorem fixed_bill {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (d : Bool) (old : Rev) (shield : C) (saved : OpenAt d tab old shield)
    (u : PointCertificate T S K) (c : X) (f : E) (origin : u.origin=shield.origin) (same : c.point=f.point) (fixed : old.point=f.point)
    (arc : if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1) (inside : f.point.1∈Ioo l.1 r.1)
    (shi : shield∈prior.selections) (eqm : old∈prior.crossings) {rows : CandidateTable T} {full : Slice (SiteInput T)}
    (log : OpenLog rows (openStart d u c) (openStop d u c) full)
    (work : v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
      sliceCredit (OpenAt.rows d saved)+8*v.fresh.length+2+37*(PhaseEvent.selections log.events).card+
        2*closedColumns (UpperChain D) (openStart d u c).toRight.1 (openStop d u c).toLeft.1) :
    ∀ forward new csp, log.ready.origins⊆new → 37≤csp →
      v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        sliceCredit (OpenAt.rows d saved)+(8+csp)*v.fresh.length+368+
        2*intervalWeight S (phaseDrop S V T all.selected forward csp) p.point.1 q.point.1+
        editedClaims (S:=S) (V:=V) (T:=T) (prior.selections.image PointCertificate.origin) new (PhaseEvent.selections log.events) csp := by
  intro forward new csp keep large
  have was := Finset.union_comm S V ▸ h.oldGP
  have now := Finset.union_comm S T ▸ h.gp
  have cuts (k : Shortcut) (m : k∈K) := (h.rev k m).shrink h.shrink (Subset.rfl : upperClosure S⊆_)
  have span := f.span_pair f ⟨le_rfl,le_rfl⟩
  have cspan : InnerSpan (UpperChain S) c.point.1 := same ▸ span
  have ospan : InnerSpan (UpperChain S) old.point.1 := fixed ▸ span
  have model : RoofSite T S D K (openStart d u c).point.1 (openStop d u c).point.1 := by
    cases d
    · exact model_between now h.dis.symm cuts u.rays.vertex.1 c.inner (selected_span u) cspan
    · exact model_between now h.dis.symm cuts c.inner u.rays.vertex.1 cspan (selected_span u)
  have priorModel : RoofSite V S D K (openStart d shield old).point.1 (openStop d shield old).point.1 := by
    cases d
    · exact model_between was h.oldDis.symm h.rev shield.rays.vertex.1 old.inner (selected_span shield) ospan
    · exact model_between was h.oldDis.symm h.rev old.inner shield.rays.vertex.1 ospan (selected_span shield)
  have bank := open_selection_bank h.edit h.left h.right d old shield saved u c origin arc (same ▸ inside) log model prior.selections shi h.reverseApart new keep csp
  have outer := open_wing_columns d old shield saved u c origin priorModel was h.oldDis.symm h.cuts h.rev prior.selections prior.crossings shi eqm h.reverseApart h.reverseSpaced
  rw [same,fixed] at outer
  simp only [columns_same,ite_self,Nat.zero_add] at outer
  have units := Nat.mul_le_mul_right (PhaseEvent.selections log.events).card large
  unfold editedClaims
  dsimp only at bank
  rw [Nat.add_mul]
  omega

theorem FringeInput.fixed_report {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (rows : CandidateTable T) (d : Bool) (f : E)
    (same : f.point=(if d then q else p).point) (inward : key d (if d then r.1 else l.1)<key d f.point.1) :
    Nonempty (EdgeReport s prior v l r d f.point.1 f rows) := by
  let arr := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  have valid (x : ℝ) : arr.Valid x := ColumnArray.valid_build _ _
  have cuts (k : Shortcut) (m : k∈G) := (h.cuts k m).shrink (Subset.rfl : upperClosure S⊆_) h.shrink
  have model := RoofSite.on_domains h.gp h.dis cuts h.domain
  have width := (h.first.bound (h.edit.old_left_link h.left).2.2.1).trans (neg_lt_neg_iff.mp (h.last.bound (neg_lt_neg (h.edit.old_right_link h.right).2.2.1)))
  cases d with
  | false =>
    change f.point=p.point at same
    change l.1<f.point.1 at inward
    obtain ⟨e,old,shield,ps,oe,arc,sm,em,⟨saved⟩⟩ := all.inward_opening prior (h.edit.old_left_link h.left).1 h.low h.first (inward.trans_eq (congrArg Prod.fst same)) h.oldGP h.oldDis h.cuts h.rev
    subst p
    change f.point=e.point at same
    have edge : e.point.1∈Ioo l.1 v.old.1 := arc
    have hit : f.point.1∈Ioo l.1 r.1 := same ▸ ⟨edge.1,edge.2.trans (h.edit.old_right_link h.right).2.2.1⟩
    have at_ : RoofSite S T U G e.point.1 f.point.1 := model.restrict le_rfl ((congrArg Prod.fst same).trans_le width.le)
    obtain ⟨u,c,origin,pt,run⟩ := restore_left_open_to h.edit h.left h.right shield old e oe f saved edge hit (congrArg Prod.fst same).symm.le h.oldGP h.oldDis h.gp h.dis cuts h.rev h.shrink at_ (by rw [same]; simp) rows arr (valid _) (valid _)
    have position : old.point.1∈Ioo l.1 v.old.1 := oe ▸ edge
    obtain ⟨log,cost⟩ := store_extension h.edit h.left h.right h.gp h.dis h.rev h.shrink rows arr valid false old shield saved u c f origin pt hit position run
    have sh := (prior.selection_iff shield).mpr sm
    have eqm : old∈prior.crossings := Finset.mem_biUnion.mpr ⟨_,em,Finset.mem_singleton_self _⟩
    exact ⟨⟨old,shield,saved,u,c,congrArg Prod.fst (oe.trans same.symm),position,pt ▸ hit,origin,pt,sh,eqm,log,fixed_bill h false old shield saved u c f origin pt (oe.trans same.symm) position hit sh eqm log cost⟩⟩
  | true =>
    change f.point=q.point at same
    change -r.1< -f.point.1 at inward
    obtain ⟨e,old,shield,qs,oe,arc,sm,em,⟨saved⟩⟩ := all.inward_opening prior (h.edit.old_right_link h.right).2.1 h.high h.last (inward.trans_eq (congrArg (fun z : Point => -z.1) same)) h.oldGP h.oldDis h.cuts h.rev
    subst q
    change f.point=e.point at same
    have edge : e.point.1∈Ioo v.old.1 r.1 := ⟨neg_lt_neg_iff.mp arc.2,neg_lt_neg_iff.mp arc.1⟩
    have hit : f.point.1∈Ioo l.1 r.1 := same ▸ ⟨(h.edit.old_left_link h.left).2.2.1.trans edge.1,edge.2⟩
    have at_ : RoofSite S T U G f.point.1 e.point.1 := model.restrict (width.le.trans_eq (congrArg Prod.fst same).symm) le_rfl
    obtain ⟨c,u,pt,origin,run⟩ := restore_right_open_to h.edit h.left h.right shield old e oe f saved edge hit (congrArg Prod.fst same).le h.oldGP h.oldDis h.gp h.dis cuts h.rev h.shrink at_ (by rw [same]; simp) rows arr (valid _) (valid _)
    have position : old.point.1∈Ioo v.old.1 r.1 := oe ▸ edge
    obtain ⟨log,cost⟩ := store_extension h.edit h.left h.right h.gp h.dis h.rev h.shrink rows arr valid true old shield saved u c f origin pt hit position run
    have sh := (prior.selection_iff shield).mpr sm
    have eqm : old∈prior.crossings := Finset.mem_biUnion.mpr ⟨_,em,Finset.mem_singleton_self _⟩
    exact ⟨⟨old,shield,saved,u,c,congrArg Prod.fst (oe.trans same.symm),position,pt ▸ hit,origin,pt,sh,eqm,log,fixed_bill h true old shield saved u c f origin pt (oe.trans same.symm) position hit sh eqm log cost⟩⟩

end DCH.Merger.Historical
