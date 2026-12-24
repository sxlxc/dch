module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkState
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
open TieBookWrapper (Name Split volume)
open Filter
namespace Mark
open Cuts (withCuts)
open Relabel (loc data)
variable {s t : Bank} {d : Directory} {I : Inputs} {x : Data} {u : Name} {f h : Heap}

theorem build (m : Merged d I f s x u h) (a : Cuts.Built s t x I)
    (dir : DirStored10 d f I.points) :
    ∃ v y z, both.Runs t v (42*x.all.length+19) t.size ∧ MarkedState d I f v y u z := by
  obtain ⟨l,r,g,k,hp,dis,lg,rk,eq,own,_⟩ := (a.materialized m).split
  obtain ⟨part,sep,away⟩ := Cuts.swapRows m.part hp dis
  have body := Cuts.attach m.bare m.body lg rk sep away (own false) (own true)
  have heads := Cuts.header a m (l:=l) (r:=r) (Cuts.head_of lg.links) (Cuts.head_of rk.links)
  let y := withCuts x l r
  obtain ⟨ls,left⟩ := plan (b:=false) m (own false) (eq false)
  obtain ⟨rs,right⟩ := plan (b:=true) m (own true) (eq true)
  obtain ⟨v,go,heap,top⟩ := run_both (fun b => (body.lanes b).extend (fun _ _ => part.read))
    heads left right
  let ws := ls++rs
  have tr : Plan y ws := ⟨ls,rs,rfl,left,right⟩
  have sub : ∀ i ∈ keys ws, i ∈ (g ∪ (k ∪ h)).keys := by
    intro i hit
    obtain ⟨w,n,rfl⟩ := List.mem_map.mp (tr.sub.subset hit)
    rw [body.cover,List.mem_toFinset];exact (refs n).1
  have part' := frame part sub
  rw [← append] at heap
  rw [← heap] at part'
  have pr : ∀ᶠ t in levels, Bridge.Projection y I (painted t I ∅) t := by
    filter_upwards [Bridge.projection m] with t p
    exact ⟨p.ok,p.nested,p.test,p.pool,p.lane,p.side,p.links,p.edges⟩
  obtain ⟨_,one⟩ := pr.exists
  refine ⟨v,data (links ws) y,_,go,part',tr.assemble body m.bare.sites m.bare.clean,
    ?_,⟨?_,m.bases.inj,?_⟩,m.legal,?_,?_,Relabel.order _ (x:=y) m.publicOrder,
    (Relabel.visible _ _).trans m.symbolic,pr.mono (fun _ => Relabel.projection _),
    fun b => (Relabel.symbolic _ _ b).trans (eq b),tr.marked body one,?_,m.bare.sites,m.bare.jumps⟩
  · intro i;rw [Relabel.header];exact top i
  · intro p n hit
    exact part'.sep _ (Finmap.mem_keys.mp hit)
      (Finmap.mem_of_lookup_eq_some (dir.1 p n).choose_spec.1)
  · rw [Relabel.all]
    intro w n
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp n
    exact m.bases.realBase q mq
  · intro b;rw [Relabel.point];exact m.sources b
  · intro p n
    obtain ⟨w,mw,e,q⟩ := m.names p n
    exact ⟨loc (links ws) w,List.mem_map_of_mem mw,e,q⟩
  intro b c mc
  obtain ⟨w,n,rfl⟩ := List.mem_map.mp mc
  cases b
  · exact lg.blank w n
  exact rk.blank w n

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
