module
public import DCH.Unified.Merger.DisjointCore.Draft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp Filter
open TieBookWrapper (winner encode delivered)
open DCH.JoinDelete.Physical (Directory)

abbrev R_front := R_core

/-- K is the input to the physical call, including any prior preparation.
The last index records whether the packet is a single lowered occurrence. -/
inductive PerturbedEdit (I : Inputs) : Finset Point → Bool → Point → List Point →
    Inputs → Finset Point → Bool → Prop
  | replace {H side p L} (legal : I.Legal) (flags : Tie.Flags I H)
      (edit : LegalReplace I side p L) (gone : p ∉ L) :
      PerturbedEdit I (Tie.prepare I H side p) side p L (I.replace side p L)
        (Tie.retire (Tie.prepare I H side p) side p) false
  | flip {H side p} (legal : I.Legal) (flags : Tie.Flags I H) (visible : p ∈ I.visible)
      (left : p ∈ I.left) (right : p ∈ I.right) (win : Tie.leader I H p = side) :
      PerturbedEdit I H side p [p] I (Tie.prepare I H (!side) p) true

def packet (lower side : Bool) (L : List Point) : List TaggedPoint :=
  L.map (if lower then fun q => ⟨q,.demoted⟩ else real ∅ side)

variable {I J : Inputs} {K G : Finset Point} {p : Point} {side lower : Bool} {L : List Point}

theorem PerturbedEdit.pivot (e : PerturbedEdit I K side p L J G lower) :
    p ∈ I.visible ∧ Tie.leader I K p = side ∧ I.Legal ∧ J.Legal := by
  cases e with
  | replace legal flags edit => exact ⟨edit.exposed,flags.target edit.present,legal,edit.result⟩
  | flip legal _ vis _ _ win => exact ⟨vis,win,legal,legal⟩

theorem packet_eval (t : Params) (b : Bool) (xs : List Point) :
    (packet false b xs).map (TaggedPoint.eval t) = encode t b xs := by
  cases b <;> simp [packet,real,TaggedPoint.eval,encode,Function.comp_def,Tie.mark]

theorem PerturbedEdit.geometry (e : PerturbedEdit I K side p L J G lower) :
    ∀ᶠ t in levels, let A := painted t I K
      let B := painted t J G
      let ys := (packet lower side L).map (TaggedPoint.eval t)
      PosState.TicketStep A side (winner t I K p) ys B ∧
        winner t I K p ∉ ys ∧ ys.length = L.length ∧
        A.report B = (delivered I J p).map (winner t J G) ∧
        (A.report B).length ≤ 1 + (I.report J).length := by
  cases e with
  | @replace H b q xs legal flags edit gone =>
    filter_upwards [TieBookWrapper.patchGeometry legal flags edit gone] with t spec
    obtain ⟨call,absent,len,out⟩ := spec
    dsimp only
    rw [packet_eval,out,List.length_map]
    exact ⟨call,absent,len,rfl,TieBookWrapper.delivered_size ..⟩
  | @flip H b q legal flags vis left right win =>
    obtain ⟨owner,high⟩ := TieBookWrapper.sharedLeader flags left right
    obtain rfl := win.symm.trans owner
    have same (xs : List Point) : splice p [p] xs = xs := by
      induction xs with
      | nil => rfl
      | cons z zs ih => by_cases h : z = p <;> simp [splice,h,ih]
    have fixed : I.replace true p [p] = I := by simp [Inputs.replace,Inputs.write,Inputs.side,same]
    have edit : LegalReplace I true p [p] := ⟨right,vis,fixed.symm ▸ legal,by rw [fixed]⟩
    filter_upwards [(TieBookWrapper.flipGeometry legal flags vis left right owner).2,
      supported I.points] with t spec sup
    obtain ⟨_,call,_,out⟩ := spec
    obtain ⟨hs,C,hc⟩ := sup
    have sub := Finset.Subset.refl I.points
    have mp := Tie.visible_point vis
    have step := hs.edit sub (I:=I) (by rw [fixed]) edit
    have own := (TieBookWrapper.padLeader hs mp I K).trans owner
    have lower := C.lower_edit (TieBookWrapper.padFlags hs sub flags) (hs.legal sub legal)
      (Tie.guarded hs sub) (Tie.confined _ sub) step (by rw [own];decide)
    have prep : Tie.prepare ((Tie.guards t.1).pad I) K true p = Tie.prepare I K true p := by
      rw [Tie.prepare,TieBookWrapper.padLeader hs mp,Tie.prepare]
    have top : C.top ((Tie.guards t.1).pad I) K p = winner t I K p := by
      simp only [Tie.Coding.top,winner,Function.comp_apply,Tie.key,TieBookWrapper.padLeader hs mp,hc]
    have diff : C.top ((Tie.guards t.1).pad I) K p ≠ C.lower p := by
      have mq := Tie.confined (Tie.guards t.1) sub (Tie.visible_point step.exposed)
      intro e
      have bad := C.injective (x₁:=Tie.key ((Tie.guards t.1).pad I) K p) (x₂:=⟨p,.low⟩)
        (Tie.mem_pool.mpr mq) (Tie.mem_pool.mpr mq) e
      simp [Tie.key,Tie.mark,own,high] at bad
    rw [prep,top,← PosState.painted_eq _ _ hc,← PosState.painted_eq _ _ hc] at lower
    rw [top] at diff
    dsimp only
    rw [out]
    simp only [delivered,ite_eq_left (Tie.visible_point vis),List.map_singleton,List.length_singleton,
      packet,ite_true,List.mem_singleton]
    have low : (⟨p,.demoted⟩ : TaggedPoint).eval t = C.lower p := by rw [Tie.Coding.lower,hc];rfl
    rw [low]
    exact ⟨⟨call.legal,lower.1,lower.2,call.before,call.after,call.apart,call.apart'⟩,
      diff,trivial,trivial,by omega⟩

end DCH.Unified.Merger.DisjointCoreFront
