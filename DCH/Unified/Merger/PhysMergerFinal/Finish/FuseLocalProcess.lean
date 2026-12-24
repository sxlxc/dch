module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseApart
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSubHeap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

namespace Restrict
variable {f q zone : Heap} {p s : Option ℕ} {word : Word}
  {left right : List Cut} {extraHeap : Heap} {D : ℕ → Prop}

theorem same (m : agrees root cs g h) :
    agrees root cs (part f g) (part f h) := by
  intro i mi
  rw [at_key,at_key,m _ mi]

theorem restrict_frame (a : Frame x h root d us gone cs g) (off : Apart x root f) :
    Frame x (part f h) root d us gone cs (part f g) := by
  refine ⟨state off a.state,stable ((off.clear d).sub a.sub) a.deck,a.order,a.seen,?_,?_,a.covered⟩
  · intro i clear
    rw [at_key,at_key,a.mask i clear]
    split <;> rfl
  obtain ⟨_,del,valid⟩ := a.model
  exact ⟨_,remove del,same valid⟩

theorem remove_apart (m : Removed root d h (x.cuts d) gone cs k) (off : Apart x root f) :
    Apart (discard x d cs) root f :=
  fun _ n => off _ (m.ids.subset (List.mem_append_left _ n))

theorem stripped_apart (a : Stripped x h root d us gone cs k g) (off : Apart x root f) :
    Apart (cleared x d cs us) root f := by
  intro i m
  rw [cleared_ids] at m
  exact remove_apart a.removed off _ m

theorem stripped (a : Stripped x h root d us gone cs k g) (off : Apart x root f) :
    Stripped x (part f h) root d us gone cs (part f k) (part f g) := by
  have cur := stripped_apart a off
  obtain ⟨m,fr,valid⟩ := a.trace
  refine ⟨remove a.removed,⟨_,restrict_frame fr off,same valid⟩,?_,?_,?_⟩
  · rw [←clean];exact state cur a.state
  · rw [←clean];exact fun b => links (cur.clear b) (a.links b)
  rw [←clean];exact packed a.packed

theorem model (a : Model x h root d l r vs gone cs k c g) (off : Apart x root f)
    (safe : ∀ i ∈ c.ids, i ∉ f) :
    Model x (part f h) root d l r vs gone cs (part f k) c (part f g) := by
  have sub : cs ⊆ x.cuts d :=
    fun _ m => a.removed.order.subset (List.mem_append_right _ m)
  exact ⟨remove a.removed,a.seen,a.covered,stable ((off.clear d).sub sub) a.deck,
    restrict_output a.out safe⟩

def memory (f : Heap) (t : TieBookWrapper.Mem) := {t with heap := part f t.heap}

theorem installed (a : Installed x dst h g root d us t)
    (off : Apart x root f) (ok : Apart dst root f) :
    Installed x dst (part f h) (part f g) root d us (memory f t) := by
  refine ⟨?_,state ok a.state,fun b => links (ok.clear b) (a.links b),packed a.compressed⟩
  rcases a.born with ⟨len,rfl,rfl⟩|⟨l,mid,r,c,k,seq,ne,m,rfl,reg⟩
  · exact .inl ⟨len,rfl,rfl⟩
  right
  refine ⟨l,mid,r,c,part f k,seq,ne,model m off ?_,rfl,reg⟩
  intro i mi
  apply ok
  exact .tail _ (cut_body (b:=d) (c:=c) (List.mem_append_left _ (by simp)) mi)

theorem processed (a : Processed x h root d us dst g t gone)
    (off : Apart x root f) (ok : Apart dst root f) :
    Processed x (part f h) root d us dst (part f g) (memory f t) gone := by
  refine ⟨state ok a.state,fun b => links (ok.clear b) (a.links b),packed a.compressed,?_⟩
  rcases a.trace with ⟨rfl,rfl,rfl,rfl⟩|⟨cs,k,m,u,v⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  refine .inr ⟨_,_,_,stripped u off,?_⟩
  rw [←clean]
  exact installed v (stripped_apart u off) ok

end Restrict
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
