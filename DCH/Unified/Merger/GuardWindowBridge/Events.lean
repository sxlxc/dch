module

public import DCH.Unified.Merger.GuardWindowBridge.Queue
public import DCH.Unified.Merger.GuardWindow.Tiling
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Schedule
open Queue Set Overlay

/-- The list of permanent contact slots is traversed from right to left,
so prepend produces search tickets in the original order. -/
structure Labels (I J : Inputs) (xs : List Event) (label : ℕ → Point)
    (moved : Finset Point) (a : Damage) where
  side : Bool
  roof : Finset Point
  cuts : Finset Shortcut
  l : ℝ
  r : ℝ
  bands : List (SiteBand (J.side side).toFinset (J.side (!side)).toFinset cuts)
  tile : SiteBand.Tiling roof l r bands
  model : RoofSite (J.side side).toFinset (J.side (!side)).toFinset roof cuts l r
  width : l < r
  localCuts : ∀ k ∈ cuts, k.Local (upperClosure (J.side side).toFinset)
    (upperClosure (J.side (!side)).toFinset)
  gp : GeneralPosition ((J.side side).toFinset ∪ (J.side (!side)).toFinset : Finset Point)
  dis : Disjoint (J.side side).toFinset (J.side (!side)).toFinset
  spans : ∀ x ∈ Icc l r, InnerSpan (UpperChain (J.side side).toFinset) x ∧
    InnerSpan (UpperChain (J.side (!side)).toFinset) x
  inside : ∀ x ∈ (J.equalities \ I.equalities) ∪ (moved : Set Point), x.1 ∈ Icc l r
  current : (moved : Set Point) ⊆ J.equalities
  cross : RemoveBridges.Edge → Point
  damaged : moved ⊆ a.bridges.image cross
  events : ((xs.reverse.map Event.slot).map label).toFinset = Queue.labels I moved bands
  once : ((xs.reverse.map Event.slot).map label).Nodup

variable {I J : Inputs} {xs : List Event} {label : ℕ → Point} {moved : Finset Point}
    {a : Damage} {qs : List Ticket}

theorem Labels.served (v : Labels I J xs label moved a)
    (out : qs.map Ticket.slot = xs.reverse.map Event.slot) :
    Events I J qs (label ∘ Ticket.slot) moved := by
  exact Queue.from_tiling v.tile v.model v.width v.localCuts v.gp v.dis v.spans v.inside
    v.current a v.cross v.damaged (by rw [← List.map_map,out];exact v.events)
    (by rw [← List.map_map,out];exact v.once)

theorem touched_unique {k f : Rows 10} (sep : k.Disjoint f)
    (keys : k.keys = (qs.map Ticket.addr).toFinset) (nd : (qs.map Ticket.addr).Nodup)
    (slots : ∀ q ∈ qs, q.slot ∈ f) (single : (qs.map Ticket.slot).Nodup) :
    (touched qs).Nodup := by
  have mem (q) (m : q ∈ qs) : q.addr ∈ k :=
    Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem m))
  clear keys
  induction qs with
  | nil => simp [touched]
  | cons q qs ih =>
    obtain ⟨i,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨j,rest⟩ := List.nodup_cons.mp single
    have here := mem q List.mem_cons_self
    have there := slots q List.mem_cons_self
    change (q.addr :: q.slot :: touched qs).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,
      ih tail (fun _ m => slots _ (.tail _ m)) rest (fun _ m => mem _ (.tail _ m))⟩⟩
    · intro m
      rcases List.mem_cons.mp m with eq|hit
      · exact sep q.addr here (eq.symm ▸ there)
      obtain ⟨y,my,h⟩ := List.mem_flatMap.mp hit
      simp at h
      exact h.elim (fun e => i (List.mem_map.mpr ⟨y,my,e.symm⟩))
        (fun e => sep q.addr here (e.symm ▸ slots y (.tail _ my)))
    intro m
    obtain ⟨y,my,h⟩ := List.mem_flatMap.mp m
    simp at h
    exact h.elim (fun e => sep q.slot (e.symm ▸ mem y (.tail _ my)) there)
      (fun e => j (List.mem_map.mpr ⟨y,my,e.symm⟩))

end Schedule

end DCH.Unified.Merger.GuardWindowBridge
