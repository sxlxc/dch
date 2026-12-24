module

public import DCH.Unified.Merger.PhysMergerImpl.Resident
public import DCH.Unified.Merger.PhysMergerImpl.Views
public import DCH.Unified.Merger.MergerReplaceCycle.SharedSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Source
open MergerReplace.Splice
open MergerReplaceCycle.Shared

variable {a b : Cut} {h f : Rows 10}

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {ads : List ℕ}
    {c : Cut} {g fresh : Rows 10} {s t : Mem} {xs : List Cell}

private theorem sharedStable (rep : Resident d dir I loc phi h) (exposed : p ∈ I.visible)
    (pair : Pair a b h (d.base p) (loc.locate p))
    (ready : Ready a b c h g (loc.locate p)) (res : Result d side L c g f fresh xs t)
    {q : Point} (m : q ∈ I.visible) {r : Row}
    (lk : h.lookup (loc.locate q) = some r) (base : r 0 = .ptr (d.base q)) :
    ∃ v, (fresh ∪ c.after g xs).lookup (loc.locate q) = some v ∧
      v 0 = .ptr (d.base q) ∧ v 5 = r 5 := by
  have away : d.base q ∉ g := by
    rw [← Finmap.mem_keys,ready.keys]
    exact rep.away q (Tie.visible_point m)
  have nv : loc.locate q ≠ c.victim := by
    intro eq
    have old : ∃ u, h.lookup c.victim = some u ∧ u 0 = .ptr (d.base p) := by
      rcases ready.hidden with ⟨_,e⟩ | ⟨_,e⟩
      · exact ⟨_,e.symm ▸ pair.other.victim,pair.secondBase⟩
      exact ⟨_,e.symm ▸ pair.edited.victim,pair.firstBase⟩
    obtain ⟨u,rd,x⟩ := old
    rw [eq,rd] at lk
    obtain rfl := Option.some.inj lk
    have same := rep.base_disjoint.2 (Tie.visible_point m) (Tie.visible_point exposed)
      (Word.ptr.inj (base.symm.trans x))
    rw [same] at eq
    rcases ready.hidden with ⟨e,k⟩ | ⟨e,k⟩
    · exact pair.distinct (e.symm.trans (eq.trans k))
    exact pair.distinct (k.symm.trans (eq.symm.trans e))
  have nc : loc.locate q ≠ c.cache := by
    obtain ⟨u,x,rd,v⟩ := pair.tagged
    intro eq
    rw [eq,ready.cache,rd] at lk
    obtain rfl := Option.some.inj lk
    rw [v] at base
    contradiction
  exact splice_keeps ready.stored res (ready.field ▸ pair.firstField) nv nc
    (ready.preserves _ _ _ (fun _ => ⟨r,lk,base,rfl⟩)) away

theorem sharedVisible (rep : Resident d dir I loc phi h) (exposed : p ∈ I.visible)
    (pair : Pair a b h (d.base p) (loc.locate p))
    (ready : Ready a b c h g (loc.locate p)) (res : Result d side L c g f fresh xs t) :
    Copy.Source (fresh ∪ c.after g xs) (.report 5) (I.visible.map (Report.shell d loc)) := by
  have aux (ps : List Point) (sub : ps ⊆ I.visible)
      (src : Copy.Source h (.report 5) (ps.map (Report.shell d loc))) :
      Copy.Source (fresh ∪ c.after g xs) (.report 5) (ps.map (Report.shell d loc)) := by
    induction ps with
    | nil => trivial
    | cons q qs ih =>
      obtain ⟨⟨r,lk,x,y⟩,_,tl⟩ := src
      obtain ⟨v,rd,w,z⟩ := sharedStable rep exposed pair ready res (q:=q) (sub List.mem_cons_self) lk x
      exact ⟨⟨v,rd,w,z.trans y⟩,trivial,ih (fun _ m => sub (.tail _ m)) tl⟩
  exact aux _ (fun _ m => m) (rep.visible)

/-- Physical splice from the two incoming links. It consumes the edited
cache and the unpublished shell in both branches. No scratch rows survive.
The resulting heap is the source edit before certificate repair. -/
theorem sharedSplice_runs (rep : Resident d dir I loc phi h) (edit : LegalReplace I side p L)
    (shared : p ∈ I.side (!side)) (pair : Pair a b h (d.base p) (loc.locate p))
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (ports : Ports s a b)
    (stored : DirStored10 d f (I.points ∪ L.toFinset)) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d f (s.reg 1) L ads) :
    let J := I.replace side p L
    ∃ t c g fresh xs, (MergerReplaceCycle.Shared.routine side a.field b.field).Runs s t
        (46*L.length+60) (s.size+2*L.length) ∧ t.reg 9 = s.reg 9 ∧
      Ready a b c h g (loc.locate p) ∧ Result d side L c g f fresh xs t ∧
      a.cache ∉ t.heap ∧ c.victim ∉ t.heap ∧
      (fresh ∪ c.after g xs).keys.card + 2 = h.keys.card + 2*L.length ∧
      J.visible = I.visible ∧ loc.Valid J ∧
      Copy.Source (fresh ∪ c.after g xs) (.report 5) (J.visible.map (Report.shell d loc)) ∧
      ReportPacket10 d t.heap loc (t.reg 0) (I.report J) [] := by
  intro J
  obtain ⟨u,c,g,go,ready,hu,ptr,packet,root,prev⟩ := prepare_runs pair heap ports cur
  have dis : g.Disjoint f := fun i m => sep i
    (Finmap.mem_keys.mp (ready.keys ▸ Finmap.mem_keys.mpr m))
  obtain ⟨v,l,ys,run,top,res⟩ := Splice.routine_runs side ready.stored hu dis stored
    (fun _ m => Finset.mem_union_right _ (List.mem_toFinset.mpr m)) (packet.symm ▸ pkt) ptr prev
  rw [ready.field] at run
  have us := go.output_size
  have vs := run.output_size
  have kept : p ∈ J.points := Tie.side_in (d:=!side) (by
    cases side <;> exact shared)
  obtain ⟨_,vis,empty⟩ := edit.retained_coordinate kept
  let v' := v.put 0 .nil
  have result : Result d side L c g f l ys v' := {res with}
  refine ⟨v',c,g,l,ys,(Routine.seq_runs 8 go (Routine.seq_runs 8 run (rClear_runs v 0))).mono
    (by omega) (by omega),?_,ready,result,ready.cache ▸ res.released.2,res.released.1,?_,
    vis,?_,?_,?_⟩
  · simp +decide [v',Store.put,top,root]
  · rw [← ready.keys]; exact res.size ready.stored
  · intro q m
    exact rep.valid_loc q (vis ▸ m)
  · rw [show J.visible = I.visible from vis]
    exact sharedVisible rep edit.exposed pair ready res
  rw [show I.report J = [] from empty]
  change v'.reg 0 = .nil
  simp [v',Store.put]


end Source

end DCH.Unified.Merger.PhysMergerImpl
