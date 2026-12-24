module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutRevision
import Mathlib.Tactic

/-! Disjointness, effectiveness, locality, and the linear size bound
for an archive containing precisely the revised cuts. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

open Probe (TableWidth TableMem)
open Tip (Register Scratch)


open CutList DisjointCoreCreate
variable {lo hi : Scratch} {d : Bool} {g' : Heap} {j k : Shortcut} {q : Cut} {y : Data}

def Restored (x y : Data) (b : Bool) (lo hi : Scratch) (d : Bool) :=
  ((y.cuts d).map Cut.symbolic).Perm ((revised x b lo hi d).map Cut.symbolic)

theorem Restored.origin (cuts : Restored x y b lo hi d) (m : q ∈ y.cuts d) :
    ∃ c ∈ x.cuts d, ∃ z, reviseSide x b lo hi d c = some z ∧ z.symbolic = q.symbolic := by
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp (cuts.subset (List.mem_map_of_mem m))
  rw [revised_eq] at mz
  obtain ⟨c,mc,out⟩ := List.mem_filterMap.mp mz
  exact ⟨_,mc,_,out,eq⟩

theorem Restored.length (cuts : Restored x y b lo hi d) :
    (y.cuts d).length ≤ (x.cuts d).length := by
  have len := cuts.length_eq
  rw [List.length_map,List.length_map,revised_eq] at len
  exact len.le.trans (List.length_filterMap_le ..)

theorem Restored.facts
    (cuts : Restored w.data y b lo hi d) (edit : PerturbedEdit I K b p xs J G flip)
    (left : Tried w false g lo) (right : Tried w true g' hi) :
    ∀ᶠ τ in levels, CutFacts y (painted τ J G) τ d := by
  filter_upwards [all_transitions edit left right d,w.post.model.exact] with τ moves old
  obtain ⟨geo,src,current⟩ := old d
  let T := ((painted τ J G).side d).toFinset
  let S := ((painted τ J G).side (!d)).toFinset
  have trace (j : Shortcut) (m : j ∈ y.family τ d) :
      ∃ c ∈ w.data.cuts d, ∃ k z, c.symbolic.evalOption τ = some k ∧
        reviseSide w.data b lo hi d c = some z ∧ z.symbolic.evalOption τ = some j ∧
        j.effective T ∧ j.Local (upperClosure S) (upperClosure T) ∧
        j.extent (upperClosure T) ⊆ k.extent (upperClosure T) := by
    obtain ⟨q,mq,eval⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
    obtain ⟨c,mc,z,rev,eq⟩ := cuts.origin mq
    obtain ⟨k,u,ek,eu,act⟩ := moves c mc z rev
    rw [←eq] at eval
    obtain rfl := Option.some.inj (eval.symm.trans eu)
    exact ⟨c,mc,k,z,ek,rev,eu,act⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [←src,List.length_map]
    exact cuts.length.trans (bounded w d)
  · intro c mc
    obtain ⟨q,mq,z,rev,eq⟩ := cuts.origin mc
    obtain ⟨k,u,_,eu,_⟩ := moves q mq z rev
    rw [eq] at eu
    unfold SymbolicCreate.SymShortcut.evalOption at eu
    split at eu
    next ok => exact ok
    contradiction
  · intro j m
    obtain ⟨_,_,_,_,_,_,_,act,loc,_⟩ := trace j m
    exact ⟨act,loc⟩
  intro j mj v mv ne
  obtain ⟨c,mc,k,z,ek,rc,ej,_,_,sub⟩ := trace j mj
  obtain ⟨q,mq,t,u,et,rq,ev,_,_,sub'⟩ := trace v mv
  have diff : k ≠ t := by
    rintro rfl
    obtain rfl := unchanged_addr w current mc mq ek et
    obtain rfl := Option.some.inj (rc.symm.trans rq)
    exact ne (Option.some.inj (ej.symm.trans ev))
  have mk : k ∈ w.data.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ek⟩)
  have mt : t ∈ w.data.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mq,et⟩)
  exact (geo.apart mk mt diff).mono sub sub'

theorem updated (old : ∀ d, Chords w.x d) (edit : PerturbedEdit I K b p xs J G flip)
    (left : Tried w false g lo) (right : Tried w true g' hi)
    (src : ∀ d, (y.lane d).map Loc.point = source J G d)
    (cuts : ∀ d, Restored w.data y b lo hi d)
    (spaced : ∀ᶠ τ in levels, ∀ d,
      ArchiveSpacing τ ((painted τ J G).side d).toFinset ((painted τ J G).side (!d)).toFinset
        (y.family τ (!d)) ((y.archive d).filter fun z => z.owner.isNone)) :
    UpdatedGeometry y J G := by
  constructor
  · intro d c mc
    obtain ⟨q,mq,e⟩ := List.mem_map.mp ((cuts d).subset (List.mem_map_of_mem mc))
    obtain ⟨l,r⟩ := revised_live old edit left right d mq
    rw [src,←show q.left.point = c.left.point from congrArg SymbolicCreate.SymShortcut.left e,
      ←show q.right.point = c.right.point from congrArg SymbolicCreate.SymShortcut.right e]
    exact ⟨l,r⟩
  have all : ∀ᶠ τ in levels, ∀ d, CutFacts y (painted τ J G) τ d :=
    eventually_all.mpr fun d => (cuts d).facts edit left right
  filter_upwards [all,spaced] with τ facts gaps
  exact fun d => ⟨facts d,gaps d⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
