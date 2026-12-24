module

public import DCH.Unified.Merger.PosState.Both
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open Reverse PhysMergerImpl

/-- The unextended ten-word view is the input to the existing DirectLinks proofs. -/
structure View (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (credit : ℕ) (h : Rows 10) (xs ys : List Site) : Prop where
  direct : DirectLocatorInv d root I loc credit h
  roots : Roots h root xs ys
  lanes : ∃ raw, DirectLinks.Overlay raw h (xs ++ ys) ∧
    Lane raw I false xs ∧ Lane raw I true ys
  left : Linked h xs ys
  right : Linked h ys xs
  away : Apart (xs ++ ys)
  outside : ∀ a ∈ xs ++ ys, a.node ∉ addresses (xs ++ ys)
  named : ∀ p ∈ I.visible, ∃ a ∈ xs ++ ys, a.point = p ∧ a.addr = loc.locate p

variable {d d' : Directory} {root credit : ℕ} {I : Inputs} {loc : LocatorTable}
    {h g : Rows 10} {xs ys : List Site}

theorem unpack (inv : DirectLocatorInv d root I loc credit h) :
    ∃ xs ys, View d root I loc credit h xs ys := by
  obtain ⟨raw,xs,ys,_,o,rt,l,r,a,b,p,_,_,away⟩ := inv.layout
  refine ⟨xs,ys,inv,rt,⟨raw,o,l,r⟩,a,b,?_,fun x m => (away x m).1,p⟩
  intro x m y n eq
  exact (away x m).1 (List.mem_flatMap.mpr ⟨y,n,by simp [eq]⟩)

namespace View
variable (v : View d root I loc credit h xs ys)
include v

theorem congr_dir (same : ∀ q ∈ I.points, d'.base q = d.base q) :
    View d' root I loc credit h xs ys := {v with direct := v.direct.rep_congr_dir same}

theorem nd : ((xs ++ ys).map Site.node).Nodup := by
  obtain ⟨_,_,l,r⟩ := v.lanes
  exact separate_nodes l r

theorem clean (a : Site) (ma : a ∈ xs ++ ys) :
    ∃ r, h.lookup a.node = some r ∧ r 7 = .nil := by
  obtain ⟨raw,o,l,r⟩ := v.lanes
  rw [o.outside _ (v.outside a ma)]
  rcases List.mem_append.mp ma with m|m
  · obtain ⟨w,k,_,z,_⟩ := (lane_nodes l).2 a m
    exact ⟨w,k,z⟩
  obtain ⟨w,k,_,z,_⟩ := (lane_nodes r).2 a m
  exact ⟨w,k,z⟩

theorem paths : Route h xs ∧ Route h ys :=
  ⟨route_of_dll v.left.1 (fun _ m => (v.left.2 _ m).2.1),
    route_of_dll v.right.1 (fun _ m => (v.right.2 _ m).2.1)⟩

theorem live (a : Site) (m : a ∈ xs ++ ys) : a.addr ∈ h := by
  obtain ⟨_,o,_⟩ := v.lanes
  obtain ⟨_,_,lk,_⟩ := o.back a m
  exact Finmap.mem_of_lookup_eq_some lk

theorem count : xs.length = I.left.length ∧ ys.length = I.right.length := by
  obtain ⟨_,_,l,r⟩ := v.lanes
  exact ⟨by simpa [Inputs.side] using congrArg List.length l.points,
    by simpa [Inputs.side] using congrArg List.length r.points⟩

theorem unchanged (c : Change true (xs ++ ys) h g) (a : Site) (m : a ∈ xs ++ ys) :
    g.lookup a.addr = h.lookup a.addr := by
  apply c.other
  intro hit
  obtain ⟨b,n,e⟩ := List.mem_map.mp hit
  exact v.away _ n _ m e.symm

theorem sealed (c : Change true (xs ++ ys) h g) : Sealed d I g := by
  intro i r lk f j ptr
  rw [c.keys]
  by_cases m : i ∈ (xs ++ ys).map Site.node
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,l,k⟩ := c.write _ ma
    obtain rfl := Option.some.inj (lk.symm.trans k)
    by_cases e : f = 7
    · subst f
      simp [Reverse.word] at ptr
      exact .inl (ptr ▸ Finmap.mem_keys.mpr (v.live _ ma))
    rw [Function.update_of_ne e] at ptr
    exact v.direct.closed_ptrs _ _ l _ _ ptr
  exact v.direct.closed_ptrs _ _ ((c.other _ m).symm.trans lk) _ _ ptr

end View

end DCH.Unified.Merger.PosState
