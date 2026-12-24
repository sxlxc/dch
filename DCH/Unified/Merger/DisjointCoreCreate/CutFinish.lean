module
public import DCH.Unified.Merger.DisjointCoreCreate.AttachCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split Name Returned values)
open DCH.JoinDelete.Physical (Directory)
namespace Cuts
variable {x : Data} {d : Directory} {I : Inputs} {h f : Heap} {s t : Bank} {u : Name}

theorem swapRows {g k z : Heap} (a : Split s.heap h f)
    (b : Split z k (g ∪ s.heap)) (c : g.Disjoint s.heap) :
    Split z (g ∪ (k ∪ h)) f ∧ g.Disjoint (k ∪ h) ∧ k.Disjoint h := by
  obtain ⟨p,q⟩ := b.swap c
  rw [a.eq] at p q
  obtain ⟨gh,gf⟩ := rows_disjoint_union_right.mp (rows_disjoint_union_right.mp p.sep).2
  obtain ⟨kh,kf⟩ := rows_disjoint_union_right.mp q
  exact ⟨⟨by rw [p.eq,Finmap.union_assoc,Finmap.union_assoc],
    rows_disjoint_union_left.mpr ⟨gf,rows_disjoint_union_left.mpr ⟨kf,a.sep⟩⟩⟩,
    rows_disjoint_union_right.mpr ⟨(rows_disjoint_union_right.mp p.sep).1,gh⟩,kh⟩

theorem header (a : Built s t x I) (m : Merged d I f s x u h) {l r : List Cut}
    (lo : Bands.slot t 6 = front (l.map Cut.addr))
    (hi : Bands.slot t 7 = front (r.map Cut.addr)) : Heads (small t) (withCuts x l r) := by
  intro i
  by_cases e : i = 6
  · subst i;exact lo
  by_cases q : i = 7
  · subst i;exact hi
  have p : i.val ≠ 6 := fun z => e (Fin.ext z)
  have v : i.val ≠ 7 := fun z => q (Fin.ext z)
  rw [restHeads _ _ _ _ (fun z => p (congrArg Fin.val z)) (fun z => v (congrArg Fin.val z))]
  exact (a.keep ⟨i.val,by omega⟩ i.isLt (fun z => p (congrArg Fin.val z))
    (fun z => v (congrArg Fin.val z))).trans (m.heads i)

theorem publish (a : Built s t x I) (m : Merged d I f s x u h) (dir : DirStored10 d f I.points) :
    ∃ v j y b, finishCoreRoutine.Runs t v (32*I.visible.length+43) (t.size+1+I.visible.length) ∧
      (small v).reg 9 = .ptr j ∧ Mounted d I y u j b ∧
      Returned (values d I ∅ u) v.heap b f ((small v).reg 0) I.visible ∧
      (∀ side, (y.lane side).map Loc.point = source I ∅ side) ∧ y.hull.map Loc.point = hull I ∧
      (∀ side, (y.cuts side).map Cut.symbolic = cutPlan I side) ∧
      (∀ side, (y.cuts side).length ≤ (y.lane side).length) ∧
      ∀ᶠ p in levels, ∀ side, CutFacts y (painted p I ∅) p side := by
  obtain ⟨l,r,g,k,hp,dis,lg,rk,eq,own,count,facts⟩ := (a.materialized m).split
  obtain ⟨part,sep,away⟩ := swapRows m.part hp dis
  have assembled := attach m.bare m.body lg rk sep away (own false) (own true)
  have heads := header a m (l:=l) (r:=r) (head_of lg.links) (head_of rk.links)
  have base : Bases d I (withCuts x l r) (g ∪ (k ∪ h)) := by
    refine ⟨?_,m.bases.inj,m.bases.realBase⟩
    intro p mp hit
    exact part.sep _ (Finmap.mem_keys.mp hit)
      (Finmap.mem_of_lookup_eq_some (dir.1 p mp).choose_spec.1)
  obtain ⟨z,j,b,go,split,cur,rep⟩ := Mounted.mount_runs (s:=small t)
    part assembled heads m.names m.publicOrder base dir
  obtain ⟨w,run,ptr,out⟩ := Mounted.publish_runs rep split.eq split.sep cur
  have sz : z.size ≤ t.size+1 := go.output_size
  have total : publishCore.Runs (small t) w (32*I.visible.length+43)
      (t.size+1+I.visible.length) :=
    (Routine.seq_runs 8 go run).mono (by omega) (by have : (small t).size = t.size := rfl;omega)
  obtain ⟨v,call,e⟩ := inCore_runs total
  subst w
  exact ⟨v,j,_,b,call,ptr,rep,out,m.sources,m.symbolic,eq,count,facts⟩

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
