module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteRate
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

def owners := traverse Find.visit

structure Filled (d : Directory) (I : Inputs) (f : Heap) (t : Bank)
    (x : Data) (u : Name) (h : Heap) (L : Lists) : Prop where
  layout : ∃ s, MarkedState d I f s x u h ∧ Tables I x s.heap t L ∧ Ports s t
  all : (edges L).Perm (mixed x.hull)

theorem owners_runs {l r} (a : BuiltCells d I f t x u h l r) :
    ∃ z L, owners.Runs t z (rate*volume I) (t.size+48*volume I) ∧ Filled d I f z x u h L := by
  obtain ⟨s,m,pass⟩ := a.layout
  obtain ⟨τ,pr,geom⟩ := (m.projection.and (seed_geometry I m.legal)).exists
  have eq : x.hull.map (Loc.eval τ) = (painted τ I ∅).visible := by
    rw [← geom.2.2.1,← m.sym,List.map_map];rfl
  obtain ⟨work_,room⟩ := bound m pr eq
  obtain ⟨tab,e⟩ := start pass
  have path := extend (path_from m.body m.part (xs:=[]) (ys:=x.hull) rfl) tab.sub
  have cur : (small t).reg 8 = first x.hull :=
    (pass.keep 8 (by decide) (by decide) (by decide)).trans (m.heads 8)
  have ini : Pending s I (painted τ I ∅) x τ (t.size+48*volume I) (mixed x.hull) t _ :=
    ⟨⟨_,tab,by rw [e,List.append_nil]⟩,pass.keep,by omega,rfl⟩
  obtain ⟨z,c,go,out⟩ := traverse_runs (visitor m pr _) ini path cur
  obtain ⟨L,fin,perm⟩ := out.state
  exact ⟨_,_,go.mono work_ le_rfl,⟨_,m,fin,out.keep⟩,perm⟩

end Log

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume)

def buildOwners : Routine R_core 10 := .seq (Bands.pin 8) buildCells Log.owners
def ownerRate := cellRate+Log.rate+49

theorem buildOwners_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t x u h L, buildOwners.Runs s t (ownerRate*volume I) (ownerRate*volume I+f.keys.card) ∧
      Log.Filled d I f t x u h L := by
  obtain ⟨y,x,u,h,l,r,one,m⟩ := buildCells_runs d I s f a b legal heap ds left right
  obtain ⟨t,L,two,pair⟩ := Log.owners_runs m
  have pos : 1 ≤ volume I := by unfold volume;omega
  have sz := one.output_size
  exact ⟨_,_,_,_,_,(Routine.seq_runs _ one two).mono (by simp only [ownerRate,Nat.add_mul];omega)
    (by simp only [ownerRate,Nat.add_mul];omega),pair⟩
end DCH.Unified.Merger.DisjointCoreCreate
