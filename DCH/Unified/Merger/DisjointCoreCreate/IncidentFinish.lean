module
public import DCH.Unified.Merger.DisjointCoreCreate.InitialIndex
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

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name volume Split)
open Bridge SymbolicCreate
namespace Log

variable {x : Data} {I J : Inputs} {d : Directory} {f h g : Heap} {s t y : Bank}
  {L : Lists} {u : Name} {p q : Loc} {τ : Params}

open Archive Incident
open TieBookWrapper (Returned values)

def close := finishCoreRoutine

theorem complete (a : Filled d I f t x u h L) (dir : DirStored10 d f I.points) :
    ∃ z r k g w, close.Runs t z w (max t.size (C_core*volume I+f.keys.card)) ∧
      (small z).reg 9 = .ptr r ∧ (∃ y, Published d I u y r g ∧ Hits.Seed y ∧ k = charge I y) ∧
      Returned (values d I ∅ u) z.heap g f ((small z).reg 0) I.visible ∧
      w+k ≤ (C_core+3256)*volume I := by
  obtain ⟨s,m,tab,ports⟩ := a.layout
  let v := attach x L
  let y := ready v
  obtain ⟨g,part,sub,inv,records⟩ := layout m tab
  have body := Log.assemble m sub inv records
  have hd := heads m tab ports
  have after_ : Assembled y g := by
    rw [show y = v from Incident.unchanged v]
    exact body
  have idx := indexing a records
  have src (b) : (y.lane b).map Loc.point = source I ∅ b :=
    (Relabel.point (label v) x b).trans (m.sources b)
  have names : ∀ p ∈ I.visible, ∃ z ∈ y.lane (Tie.leader I ∅ p),
      z.point = real ∅ (Tie.leader I ∅ p) p ∧ z.addr = u p := by
    intro p n
    obtain ⟨q,n,e,i⟩ := m.names _ n
    exact ⟨_,List.mem_map_of_mem (f:=Relabel.loc (label v)) n,e,i⟩
  have base : Bases d I y g := by
    refine ⟨?_,m.bases.inj,?_⟩
    · intro p n hit
      exact part.sep _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some (dir.1 p n).choose_spec.1)
    rw [show y.all = v.all.map (Relabel.loc (label v)) from everything ..]
    intro z n
    obtain ⟨q,nq,rfl⟩ := List.mem_map.mp n
    exact m.bases.realBase q nq
  have head : Heads (small t) y := by
    intro i;rw [show headerRow y = headerRow v from header_eq ..];exact hd i
  obtain ⟨z,r,k,c,two,ptr,rep,out,bound⟩ := idx.finish m.legal after_ (mapped m L)
    ((Relabel.visible (label v) x).trans m.sym) src names (Relabel.order (x:=x) (label v) m.order)
    part head base dir (initialTrees records) (originalHits a)
  have cap := idx.capacity m.legal after_ src
  rw [mass] at cap
  have pos : 1 ≤ volume I := by unfold volume;omega
  exact ⟨z,r,_,k,_,two.mono le_rfl (le_max_right ..),ptr,⟨_,rep,seeded a rep,rfl⟩,out,by rw [Nat.add_mul];omega⟩

end Log
end DCH.Unified.Merger.DisjointCoreCreate
