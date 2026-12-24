module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecWitness
import Mathlib.Tactic

/-! Reuse the physical guard transfer for a buried pivot. Its two neighbors are marked by the original cut even when an endpoint is historical. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}


namespace Inside
variable (w : Inside root I J K G u b flip p pkt h g x a lo hi)
  (model : Forecast x y I J K G b flip a lo hi pkt vs)
include w model

theorem packet_points : vs.map Loc.point = packet flip b pkt := by
  obtain ⟨pre,tail,old,lane⟩ := model.span
  obtain ⟨left,right,prior,current⟩ := w.plan.current
  have nd := ((bare w.layout).lane b).of_map
  obtain ⟨rfl,eq⟩ := FingerTree24Mut.nodup_append_mid_inj
    (pre1:=pre) (suf1:=a.pivot::hi::tail) (pre2:=left) (suf2:=a.pivot::hi::right) (x:=lo)
    (by simpa [old] using nd) (by simpa using old.symm.trans prior)
  obtain rfl := (List.cons.inj (List.cons.inj eq).2).2
  let points := (packet flip b pkt).map (fun q => { lo with point := q })
  have same : points.map Loc.point = packet flip b pkt := by simp [points,Function.comp_def]
  have test := (model.src b).trans (current _ same).symm
  rw [lane] at test
  simp only [List.map_append] at test
  exact (List.append_cancel_left (List.append_cancel_right test)).trans same

theorem brackets (d : Bool) :
    ∀ c ∈ y.cuts d, ∃ l r, DisjointCore.Bracket (y.lane d) c l r := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  have guards := model.interior_guard_rows post w.call (w.packet_points model) (w.tips b)
    (fun _ _ e => ⟨.inl (w.buried.left.trans e),.inl (w.buried.right.trans e)⟩)
  intro c mc
  obtain ⟨l,r,br,_⟩ := guards d c mc
  exact ⟨l,r,br⟩

theorem runs (d : Bool) :
    ∀ᶠ τ in levels, ∀ c ∈ y.cuts d, ∃ l r, DisjointCore.Bracket (y.lane d) c l r ∧
      ∀ v ∈ y.lane d, v.shortcut = some c.addr ↔
          (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (r.eval τ).1 := by
  refine (eventually_all_finite (y.cuts d).finite_toSet).mpr fun c mc => ?_
  obtain ⟨l,r,br⟩ := w.brackets model d c mc
  exact br.run.mono fun _ test => ⟨l,r,br,test.2⟩

theorem tags : TaggedCuts y := by
  intro d c mc
  obtain ⟨z,mz,_,left,right⟩ := model.cuts d c mc
  rw [left,right]
  exact w.ends d z (retained_mem.mp mz).1

theorem after_tips (d : Bool) : HistoricalTips y J G d := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  exact model.historical post w.call (w.tips d)

end Inside

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
