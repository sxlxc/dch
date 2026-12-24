module

public import DCH.Merger.ReestablishConsumeJoin
public import DCH.Merger.ExtensionSpacing
import Mathlib.Tactic

/-! Each new selection in a coalesced reverse streak is either a packet
point or an old unselected point. Distinct retained pivots release the
selection credit of Definition 22. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Historical Overlay
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {table : CandidateTable T} {tab : CandidateTable V}
local notation "C" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "Rev" => EdgeEquality V S K
local notation "D" => discretize S K

theorem EventList.streak_origin {p q : SiteEnd T S K} {es} (events : EventList (sharpWindows T D) p q es) (ready : HeldSites table p q) (model : RoofSite T S D K p.point.1 q.point.1)
    {z : Point} (m : z∈PhaseEvent.selections es) :
    z∈upperVertices T ∧ z∈_root_.interior (upperClosure S) ∧ z.1∈Ioo p.point.1 q.point.1 := by
  obtain ⟨e,h,hit⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  obtain ⟨a,b,v,c,rfl,same⟩ := events.on_streak ready model |>.2 e h
  change some c.origin=some z at hit
  obtain rfl := Option.some.inj hit
  exact ⟨c.rays.vertex,interior_mono inter_subset_left c.inside,same ▸ events.interior _ h⟩

theorem JoinedLog.selected_origin {p q : New} (log : JoinedLog table p q) (model : RoofSite T S D K p.origin.1 q.origin.1)
    {z : Point} (m : z∈PhaseEvent.selections log.events) :
    z∈upperVertices T ∧ z∈interior (upperClosure S) ∧ z.1∈Ioo p.origin.1 q.origin.1 := log.ordered.streak_origin log.ready model m

theorem JoinedLog.formerly_unselected {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) {e f : Rev} {i j : C}
    (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j))
    (el : e.point.1∈Ioo l.1 v.old.1) (fr : f.point.1∈Ioo v.old.1 r.1) {p q : New}
    (pi : p.origin=i.origin) (qj : q.origin=j.origin) (log : JoinedLog table p q) (model : RoofSite T S D K p.origin.1 q.origin.1)
    (Q : Finset C) (hi : i∈Q) (hj : j∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    {z : Point} (m : z∈PhaseEvent.selections log.events) :
    z∈v.fresh ∨ (z∈V ∧ z∉Q.image PointCertificate.origin) := by
  obtain ⟨vertex,_,interior⟩ := log.selected_origin model m
  rw [pi,qj] at interior
  have pre : i.origin.1<e.point.1 := L.valid.2.1.1
  have post : f.point.1<j.origin.1 := R.valid.2.1.1
  have pl := edit.left_target_covers left i.rays.vertex (pre.trans el.2)
  have rq := edit.right_target_covers right j.rays.vertex (fr.1.trans post)
  have mem : z∈closedPart (UpperChain T) i.origin.1 j.origin.1 := List.mem_filter.mpr ⟨mem_upperChain.mpr vertex,decide_eq_true (Ioo_subset_Icc_self interior)⟩
  rw [edit.join_parts left right _ _ _ _ pl el.1 el.2 fr.1 fr.2 rq] at mem
  rcases List.mem_append.mp mem with ll|rr
  · rcases List.mem_append.mp ll with ll|add
    swap
    · exact .inl add
    obtain ⟨vtx,within⟩ := List.mem_filter.mp ll
    refine .inr ⟨upperVertices_subset _ (mem_upperChain.mp vtx),?_⟩
    rintro h
    obtain ⟨c,has,rfl⟩ := Finset.mem_image.mp h
    have hit := L.no_selection (by simpa [SiteEnd.names]) apart c has (of_decide_eq_true within)
    have same : c=i := by simpa [SiteEnd.names] using hit
    exact interior.1.ne (congrArg (fun x : C => x.origin.1) same.symm)
  · obtain ⟨vtx,within⟩ := List.mem_filter.mp rr
    refine .inr ⟨upperVertices_subset _ (mem_upperChain.mp vtx),?_⟩
    rintro h
    obtain ⟨c,has,rfl⟩ := Finset.mem_image.mp h
    have hit := R.no_selection (by simpa [SiteEnd.names]) apart c has (of_decide_eq_true within)
    have same : c=j := by simpa [SiteEnd.names] using hit
    exact interior.2.ne (congrArg (fun x : C => x.origin.1) same)

/-- The phase drop is counted only on old points selected by this run. -/
theorem streak_selection_bank {v : SpliceView} (edit : v.Valid V T) (sel old new : Finset Point)
    (past : ∀ z∈sel, z∈v.fresh ∨ (z∈V ∧ z∉old)) (live : ∀ z∈sel, z∈T ∧ z∈interior (upperClosure S))
    (keep : sel⊆new) (csp : ℕ) : csp*sel.card≤csp*v.fresh.length+ ∑ z∈sel∩V,
      ((phase V S old z).credit csp-(phase T S new z).credit csp) := by
  let drop (z : Point) := (phase V S old z).credit csp - (phase T S new z).credit csp
  have pay (z) (mem : z∈sel∩V) : drop z=csp := by
    obtain ⟨hit,oldMem⟩ := Finset.mem_inter.mp mem
    have no := ((past z hit).resolve_left (fun h => edit.freshInputs z h oldMem)).2
    obtain ⟨now,inside⟩ := live z hit
    have stored := keep hit
    simp only [drop,phase,inside,no,now,oldMem,stored,not_true_eq_false,↓reduceIte,Phase.credit]
    omega
  have sum : (∑ z∈sel∩V,drop z)=csp*(sel∩V).card := by
    calc
      _ = ∑ _z∈sel∩V,csp := Finset.sum_congr rfl pay
      _ = _ := by simp [Nat.mul_comm]
  have small : sel \ V ⊆ v.fresh.toFinset := by
    intro z mem
    obtain ⟨hit,oldMem⟩ := Finset.mem_sdiff.mp mem
    exact List.mem_toFinset.mpr ((past z hit).resolve_right (fun h => oldMem h.1))
  have bound := (Finset.card_le_card small).trans (List.toFinset_card_le _)
  change csp*sel.card≤csp*v.fresh.length+∑ z∈sel∩V,drop z
  rw [sum,←Finset.card_sdiff_add_card_inter sel V,Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left csp bound) _

theorem JoinedLog.selection_bank {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) {e f : Rev} {i j : C}
    (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j))
    (el : e.point.1∈Ioo l.1 v.old.1) (fr : f.point.1∈Ioo v.old.1 r.1) {p q : New}
    (pi : p.origin=i.origin) (qj : q.origin=j.origin) (log : JoinedLog table p q) (model : RoofSite T S D K p.origin.1 q.origin.1)
    (Q : Finset C) (hi : i∈Q) (hj : j∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (new : Finset Point) (keep : log.ready.origins⊆new) (csp : ℕ) :
    let sel := PhaseEvent.selections log.events
    csp*sel.card ≤ csp*v.fresh.length + ∑ z∈sel∩V,
      ((phase V S (Q.image PointCertificate.origin) z).credit csp - (phase T S new z).credit csp) := by
  apply streak_selection_bank edit _ _ _ (fun _ mem => log.formerly_unselected edit left right L R el fr pi qj model Q hi hj apart mem)
    _ (log.kept.trans keep)
  intro z mem
  obtain ⟨vert,inside,_⟩ := log.selected_origin model mem
  exact ⟨upperVertices_subset _ vert,inside⟩

end DCH.Merger
