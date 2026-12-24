module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.DisjointCore.Draft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore PerturbCmp
open scoped Classical

private theorem contacts (xs : List SourceTag) (p : Option SourceTag) :
    ((bridgesFrom p xs).map Prod.fst).Sublist ((p.toList ++ xs).map SourceTag.point) ∧
    ((bridgesFrom p xs).map Prod.snd).Sublist (xs.map SourceTag.point) := by
  induction xs generalizing p with
  | nil => simp [bridgesFrom]
  | cons q xs ih =>
    obtain ⟨a,b⟩ := ih (some q)
    change List.Sublist _ (q.point :: xs.map SourceTag.point) at a
    rw [bridgesFrom]
    cases p with
    | none => exact ⟨a,b.cons _⟩
    | some v =>
      simp only [incoming,Option.bind_some]
      by_cases e : (if q.left then v.left else v.right) = true
      · rw [ite_eq_left e];exact ⟨a.cons _,b.cons _⟩
      rw [ite_eq_right e];exact ⟨a.cons_cons _,b.cons_cons _⟩

theorem bridge_contacts {J : Inputs} (legal : J.Legal) (d : Bool) :
    ((initialBridges J.left J.right).1.map (if d then Prod.snd else Prod.fst)).Nodup := by
  have eq : (staticUnion J.left J.right).1 = J.visible :=
    staticUnion_correct _ _ (legal.1 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
      (legal.2 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
  have nd : J.visible.Nodup := (upperChain_increasing J.points).imp
    (fun h e => h.ne (congrArg Prod.fst e))
  simp only [initialBridges,eq,(annotate_correct J legal).1]
  obtain ⟨l,r⟩ := contacts (J.visible.map (SourceTag.ofPoint J)) none
  have simple : ((J.visible.map (SourceTag.ofPoint J)).map SourceTag.point).Nodup := by
    simpa [Function.comp_def,SourceTag.ofPoint] using nd
  cases d
  · exact l.nodup simple
  exact r.nodup simple

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ}

def owners (x : Data) := x.both.filterMap SiteData.owner

theorem unique_contact_before (l : BareLogical x I H u) (d : Bool) :
    ((owners x).map (fun o => o.dst d)).Nodup := by
  obtain ⟨t,pad,c,_⟩ := l.geometry.exists
  have nd := (c.bridges.map (if d then Prod.snd else Prod.fst)).nodup_iff.mpr
    (bridge_contacts pad.legal d)
  rw [List.map_map] at nd
  apply List.Nodup.of_map (Loc.eval t)
  rw [List.map_map]
  cases d <;> exact nd

theorem owner_unique_before (l : BareLogical x I H u) {d : Bool} {o z : OwnerRec}
    (a : o ∈ owners x) (b : z ∈ owners x) (eq : o.dst d = z.dst d) : o = z :=
  List.inj_on_of_nodup_map (unique_contact_before l d) a b eq

theorem unique_contact (l : Logical x I H u) (d : Bool) :
    ((owners x).map (fun o => o.dst d)).Nodup := unique_contact_before l.bare d

theorem owner_unique (l : Logical x I H u) {d : Bool} {o z : OwnerRec}
    (a : o ∈ owners x) (b : z ∈ owners x) (eq : o.dst d = z.dst d) : o = z :=
  owner_unique_before l.bare a b eq

/-- The two contacts of an exposed vertex account for all incoming jumps. -/
theorem incoming_unique (l : Logical x I H u) {b d : Bool} {i k j : ℕ}
    (a : x.jump b i d = some j) (c : x.jump b k d = some j)
    (simple : (x.lane b).Nodup) : i = k := by
  obtain ⟨s,m,o,n,_,_,_,src,dst⟩ := l.bypasses b i d j a
  obtain ⟨s',m',o',n',_,_,_,src',dst'⟩ := l.bypasses b k d j c
  obtain rfl := owner_unique l (d:=d) (List.mem_filterMap.mpr ⟨s,m,n⟩)
    (List.mem_filterMap.mpr ⟨s',m',n'⟩) (Option.some.inj (dst.symm.trans dst'))
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp src
  obtain ⟨hk,g⟩ := List.getElem?_eq_some_iff.mp src'
  exact (List.Nodup.getElem_inj_iff simple).mp (h.trans g.symm)

end DCH.Unified.Merger.DisjointCoreFront
