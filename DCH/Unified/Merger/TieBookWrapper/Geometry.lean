module
public import DCH.Unified.Merger.TieBookWrapper.Padding
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open PerturbCmp PosState Filter
variable {I : Inputs} {H : Finset Point} {p : Point} {side : Bool} {L : List Point}
local notation "after_" => I.replace side p L
local notation "mid_" => Tie.prepare I H side p
local notation "last_" => Tie.retire (Tie.prepare I H side p) side p

def winner (t : Params) (I : Inputs) (H : Finset Point) := Tie.image t.2 ∘ Tie.key I H
def encode (t : Params) (side : Bool) (L : List Point) := L.map (Tie.image t.2 ∘ Tie.mark ∅ side)

theorem delivered_mem {J : Inputs} (edit : LegalReplace I side p L) (eq : I.replace side p L = J) :
    ∀ q ∈ delivered I J p, q ∈ J.visible := by
  subst J
  intro q m
  unfold delivered at m
  split at m
  · rename_i live
    rw [List.mem_singleton.mp m,(edit.retained_coordinate live).2.1]
    exact edit.exposed
  exact (List.mem_filter.mp m).1

theorem delivered_size (I J : Inputs) (p : Point) :
    (delivered I J p).length ≤ 1 + (I.report J).length := by
  unfold delivered;split <;> simp

theorem shared_iff (legal : I.Legal) (edit : LegalReplace I side p L) (gone : p ∉ L) :
    p ∈ (after_).points ↔ p ∈ I.side (!side) := by
  have erased := Tie.erased legal edit gone
  cases side <;> simp [Inputs.points,Inputs.replace,Inputs.side,Inputs.write] at erased ⊢ <;>
    simp [erased]

theorem encoded_absent {U : Finset Point} (C : Tie.Coding U) (A : Inputs) (K : Finset Point)
    (past : p ∈ U) (fresh : ∀ q ∈ L, q ∈ U) (gone : p ∉ L) :
    C.top A K p ∉ C.encode side L := by
  intro bad
  obtain ⟨q,hq,e⟩ := List.mem_map.mp bad
  have a : Tie.mark ∅ side q ∈ Tie.pool U := Tie.mem_pool.mpr (fresh q hq)
  have b : Tie.key A K p ∈ Tie.pool U := Tie.mem_pool.mpr past
  have same := C.injective a b e
  exact gone ((show q = p from congrArg Tie.Mark.pt same) ▸ hq)

/-- The prepared call consumes one ordinary encoded packet. Its exact ordered
report is the finite packet specified by replaceCore_runs, with no guard rows. -/
theorem patchGeometry (legal : I.Legal) (flags : Tie.Flags I H) (edit : LegalReplace I side p L)
    (gone : p ∉ L) :
    ∀ᶠ t in levels,
      TicketStep (painted t I mid_) side (winner t I mid_ p) (encode t side L)
        (painted t after_ last_) ∧
      winner t I mid_ p ∉ encode t side L ∧ (encode t side L).length = L.length ∧
      (painted t I mid_).report (painted t after_ last_) =
        (delivered I after_ p).map (winner t after_ last_) := by
  let J := after_
  let U := I.points ∪ J.points
  have old : I.points ⊆ U := Finset.subset_union_left
  have new : J.points ⊆ U := Finset.subset_union_right
  have mp := old (Tie.visible_point edit.exposed)
  filter_upwards [supported U] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  let f := Tie.guards t.1
  have ok := padFlags hs old flags
  have step := hs.edit old new edit
  have valid := hs.legal old legal
  have sub := Tie.confined f old
  have guard := Tie.guarded hs old
  have eq : (f.pad I).replace side p L = f.pad J := hs.commute old edit.present L
  have next : ((f.pad I).replace side p L).points ⊆ f.full U := by rw [eq];exact Tie.confined f new
  have gd : Tie.Guarded ((f.pad I).replace side p L) := by rw [eq];exact Tie.guarded hs new
  have call := C.patch_edit ok valid guard sub step next gone
  have out := C.delivery ok valid sub guard step next gd gone
  have prep : Tie.prepare (f.pad I) H side p = mid_ := by
    rw [Tie.prepare,padLeader hs mp,Tie.prepare]
  rw [eq,prep] at call out
  have top (A : Inputs) (K : Finset Point) (q : Point) (mq : q ∈ U) :
      C.top (f.pad A) K q = winner t A K q := by
    simp only [Tie.Coding.top,winner,Function.comp_apply,Tie.key,padLeader hs mq,hc,f]
  have code : C.encode side L = encode t side L := by
    simp only [Tie.Coding.encode,Tie.Coding.cell,encode,hc]
  rw [top I _ _ mp,code] at call
  rw [painted_eq I _ hc,painted_eq J _ hc]
  refine ⟨⟨C.legal sub valid _,call.1,call.2,C.gp sub valid _,
    C.gp (Tie.confined f new) (hs.legal new edit.result) _,C.disjoint sub _,
    C.disjoint (Tie.confined f new) _⟩,?_,List.length_map ..,?_⟩
  · rw [← code,← top I _ _ mp]
    exact encoded_absent C _ _ (sub (Tie.visible_point step.exposed))
      (fun _ hq => next (Tie.side_in (Tie.inserted valid step gone hq))) gone
  rw [out,hs.report old new,delivered]
  have iff := padPoints hs mp J
  by_cases live : p ∈ J.points
  · rw [ite_eq_left (iff.mpr live),ite_eq_left live,List.map_singleton,top J _ _ mp]
  rw [ite_eq_right (mt iff.mp live),ite_eq_right live]
  exact List.map_congr_left fun q mq => top J _ q (new (Tie.visible_point (List.mem_filter.mp mq).1))

end DCH.Unified.Merger.TieBookWrapper
