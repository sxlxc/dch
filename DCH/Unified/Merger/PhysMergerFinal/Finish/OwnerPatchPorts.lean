module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchGraph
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
namespace OwnerPatch
open GraphRows SpineCore.Init SpineCore.Init.Cross
open TieBookWrapper (Row)
variable {x : Data} {root i : ℕ} {h g k : Heap} {tab : IncidentTable}
  {v : Saved} {dest : Map} {r : Row} {w : SpineBack.Window} {I : Inputs} {G : Finset Point}

open PinCourse
open Start.Ticket (caption)
variable {base : Heap}

def Tokens (v : Saved) :=
  ∀ p, enabled v p → Pointer (v (caption p.2 2)) ∧ Pointer (v (caption p.2 3))

theorem Rewired.cache (a : Rewired x h g) (graph : Graph x root base)
    {l : Loc} (m : l ∈ x.all) : g.lookup l.cache = h.lookup l.cache :=
  a.off _ fun hit => (outside graph hit).2.1 (List.mem_map_of_mem m)

theorem Effect.circuit (a : Effect h g v dest OwnerPatch.keys) (lands : Lands x v dest)
    (tokens : Tokens v) (graph : Graph x root base) (ord : Interval x w)
    (c : Circuit x h w) : Circuit x g w := by
  have patch := a.rewire lands
  have stable {ns : List ℕ} (sub : ns ⊆ (spine x).map SiteData.addr) (line : Extract.line h ns) :
      Extract.line g ns := by
    have eq : ∀ i ∈ ns, g.lookup i = h.lookup i :=
      fun i m => patch.off i fun hit => (outside graph hit).2.2.2 (sub m)
    exact ⟨line.1.move fun i mi q lk => ⟨_,(eq _ mi).trans lk,rfl⟩,
      line.2.move fun i mi q lk => ⟨_,(eq _ (List.mem_reverse.mp mi)).trans lk,rfl⟩⟩
  refine ⟨c.plain,stable ?_ c.west,stable ?_ c.fresh,?_,?_⟩
  · rw [ord.order]
    intro i hi
    simp only [Window.left,Window.right,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · rw [ord.order]
    intro i hi
    simp only [Window.fresh,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · intro o mo r lk
    by_cases e : hit v dest OwnerPatch.keys o.addr
    · obtain ⟨p,_,mp,_,_,_,_,rd,l,u,_⟩ := a.wrote _ e
      cases Option.some.inj (lk.symm.trans rd)
      rw [l,u]
      exact tokens _ mp
    exact c.owner o mo r ((a.off _ e).symm.trans lk)
  intro d z mz
  obtain ⟨_,_,br,_,lk,ptr⟩ := c.cut d z mz
  exact ⟨_,_,br,_,(patch.off _ fun hit => (outside graph hit).2.2.1
    (List.mem_map_of_mem (Cut.both mz))).trans lk,ptr⟩

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
