module

public import DCH.Hull.ChartSlotSoloTopReach
import Mathlib.Tactic

/-! Both calls on the one physical trace meet their logical postconditions. The same final heap represents two live merger tables and both threaded views with their actual counts, locators and downward links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}

structure Accepted (fork : Mounted H K d S T A B l r child leaf root) (s : Descent.Machine)
    (x : Cell) (p : Point) (side : Bool) (outside : p∉(if side then S else T))
    (b : Descent.Machine) (W : Rows 9) : Prop where
  path : Trace fork x p side outside s b W
  reply : let I := inputsAt false S T
          let output := I.report (I.replace side p [])
          let D := if side then S else T
          let before := Upper.side (S∪T)
          let after_ := Upper.side D
          Merger.LegalReplace before false p output ∧ before.replace false p output=after_ ∧
            before.report after_=output
  stored : let I := inputsAt false S T
           let output := I.report (I.replace side p [])
           let D := if side then S else T
           ∃a J,∃issued : Wire.Issued fork x p side J a,
           let q := model issued outside
           ∃low high left right fresh entries,
             q.Next W ∧ (table W q.survivors).Valid q.output ∧
             (∀v∈q.input.visible,v∈q.output.visible → locate q.survivors v=q.loc v) ∧
             Updated fork W D high entries ∧
             Counted W child low ∧ Counted W root (left++fresh++right) ∧
             JoinDelete.Physical.JoinVisibility.HullList d W D low ∧
             JoinDelete.Physical.JoinVisibility.HullList d W D (left++fresh++right) ∧
             (∀v∈low,Issued q d W child v) ∧
             (∀v∈left++fresh++right,Reach W d root entries low v) ∧
             fresh.map Cell.point=output ∧
             JoinDelete.Physical.LocatorPublication.Published W (locate entries) fresh ∧
             (output.map (locate entries)).map (read W)=output.map some ∧
             b.reg 0=Merger.Physical.SourceSplice.firstWord fresh
               (Merger.Physical.SourceSplice.headAddr right) ∧
             b.reg 1=Merger.Physical.SourceSplice.ptr (Merger.Physical.SourceSplice.headAddr right) ∧
             b.reg 2=.ptr x.addr ∧ b.reg 4=.ptr root

theorem Trace.accept {s} (path : Trace fork x p side outside s b W)
    (src : Children H d S T l r A B) (single : (if side then T else S)={p}) (pt : x.point=p) :
    Accepted fork s x p side outside b W := by
  obtain ⟨a,J,t,G,u,M,U,V,pre,post,xs,y,P,Q,L,R,z,zs,r,ok,snd,eq,_⟩ := path.records
  obtain ⟨legal,next,report,order⟩ := snd.call outside single
  rw [eq] at legal next report order
  have state := snd.updated outside src pt
  have names := snd.links outside src pt
  have hull := snd.hull outside src pt
  have low := snd.carry outside
  refine ⟨path,⟨legal,next,report⟩,?_⟩
  dsimp only
  refine ⟨a,J,r.issued,pre++xs++post,_,P,Q,Upper.above zs,postTable W L R zs,
    low,valid low,r.result.stable,state,snd.lower outside,snd.body.counted,
    ⟨(snd.lower outside).chain.cells,ok.body.points,ok.body.handles⟩,hull,(fun _ h => snd.below outside h),names,order,
    ?_,?_,snd.output.front,snd.output.stop,snd.output.old,snd.output.parent⟩
  · intro v hv
    exact (names v (List.mem_append_left _ (List.mem_append_right _ hv))).handle
  rw [List.map_map,←order]
  apply List.map_congr_left
  intro p hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  have vis : v.point∈(Upper.side (if side then S else T)).visible := by
    rw [Upper.visible,←hull.points]
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hv))
  exact state.2.1 _ vis

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
