module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Recovery
import Mathlib.Tactic

/-! A raised cut is a new chord. Its local geometry is independent of
the previous equation, and the archive must reference the new family. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open DisjointCoreCreate
open Archive Incident
open Bridge
set_option maxRecDepth 4096


def GeometryAt (x : Data) (J : Inputs) (t : Params) :=
  ∀ b, CutFacts x J t b ∧
    ArchiveSpacing t (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))
      ((x.archive b).filter fun z => z.owner.isNone)

structure UpdatedGeometry (x : Data) (J : Inputs) (G : Finset Point) : Prop where
  chords : ∀ b, Chords x b
  facts : ∀ᶠ t in levels, GeometryAt x (painted t J G) t

theorem GeometryAt.strict {x : Data} {J : Inputs} {t : Params}
    (facts : GeometryAt x J t) (legal : J.Legal) (chords : ∀ b, Chords x b)
    (lanes : ∀ b, (x.lane b).map (Loc.eval t) = J.side b)
    (b : Bool) (k : Shortcut) (m : k ∈ x.family t b) :
    StrictLocal k (J.side (!b)).toFinset (J.side b).toFinset := by
  have vert {q : Loc} (hit : q.point ∈ (x.lane b).map Loc.point) :
      q.eval t ∈ upperVertices (J.side b).toFinset := by
    obtain ⟨w,mw,e⟩ := List.mem_map.mp hit
    have mem : w.eval t ∈ upperVertices (J.side b).toFinset := by
      rw [←mem_upperChain,←legal.side_canonical,←lanes]
      exact List.mem_map_of_mem mw
    simpa only [Loc.eval,e] using mem
  obtain ⟨act,local_⟩ := (facts b).1.active k m
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  obtain ⟨l,r⟩ := chords b c mc
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact Cuts.strictLocal_of_vertices (vert l) (vert r) act local_
  contradiction

end DCH.Unified.Merger.PhysMergerFinal.Finish
