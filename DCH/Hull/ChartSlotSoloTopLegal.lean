module

public import DCH.Hull.ChartSlotSoloTopCount
import Mathlib.Tactic

/-! The upper replacement is legal. Its caller supplies exactly the ordered lower report, and its own report selects the same list because the right source is empty. -/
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

theorem Model.top_call (q : Model) :
    let I := Upper.side ({q.p}∪q.other)
    let J := Upper.side q.other
    Merger.LegalReplace I false q.p q.revealed ∧ I.replace false q.p q.revealed=J ∧
      I.report J=q.revealed := by
  have rem : Removal (fun _ => true) ({q.p}∪q.other) q.other q.p := by
    refine ⟨Finset.subset_union_right,q.separate,?_⟩
    intro a ha ne _
    exact (Finset.mem_union.mp ha).resolve_left (fun h => ne (Finset.mem_singleton.mp h))
  have hit : q.p∈UpperChain (({q.p}∪q.other)∪∅) := by simpa using q.hit
  obtain ⟨legal,eq⟩ := rem.legal_call false hit (by simp)
  exact ⟨legal,eq,by simp [Upper.side,Merger.Inputs.report,newlyVisible,revealed]⟩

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

theorem Second.former (snd : Second outside ok b U V W P Q L R z zs) :
    let c := fork.fork.upperCache
    Upper.State M c.retained.regs (S∪T) fork.fork.topDir c.l c.r (L++z::R) c.entries := by
  let c := fork.fork.upperCache
  have old := ok.top
  unfold AtTop at old
  have none : fork.fork.upperCache.b=[] := by
    have eq := old.right
    change fork.fork.upperCache.b.map Cell.point=UpperChain ∅ at eq
    rw [Upper.empty] at eq;exact List.map_eq_nil_iff.mp eq
  dsimp only at old ⊢
  rw [none,snd.private_] at old
  exact old

theorem Second.call (snd : Second outside ok b U V W P Q L R z zs)
    (single : (if side then T else S)={p}) :
    let I := Upper.side (S∪T)
    let J := Upper.side (if side then S else T)
    let packet := xs.map Cell.point
    Merger.LegalReplace I false p packet ∧ I.replace false p packet=J ∧
      I.report J=packet ∧ (Upper.above zs).map Cell.point=packet := by
  let q := model res.issued outside
  have set_ : S∪T={p}∪(if side then S else T) := by
    rw [←single];cases side <;> simp [Finset.union_comm]
  dsimp only
  rw [set_]
  have first : xs.map Cell.point=q.revealed := ok.ordered
  have last : (Upper.above zs).map Cell.point=xs.map Cell.point := by
    rw [←snd.body.ordered,Upper.above,List.map_map,List.map_map]
    rfl
  rw [first] at last ⊢
  exact ⟨q.top_call.1,q.top_call.2.1,q.top_call.2.2,last⟩

theorem Second.order (snd : Second outside ok b U V W P Q L R z zs) (pt : x.point=p) :
    let after_ := UpperChain (if side then S else T)
    (L++Upper.aside zs++R).map Cell.point=after_ ∧
    (P++Upper.above zs++Q).map Cell.point=after_ := by
  let q := model res.issued outside
  have splitLeft : q.before=L.map Cell.point++q.p::R.map Cell.point := by
    have data := (snd.former outside).left
    change (L++z::R).map Cell.point=UpperChain (S∪T) at data
    rw [prior,←data,List.map_append,List.map_cons,snd.pivot];rfl
  have splitRight : q.before=P.map Cell.point++q.p::Q.map Cell.point := by
    rw [prior,←fork.fork.upperHull.points,snd.active,List.map_append,List.map_cons,pt];rfl
  have labels : (Upper.aside zs).map Cell.point=q.revealed := by
    rw [←show xs.map Cell.point=q.revealed from ok.ordered,←snd.body.ordered,
      Upper.aside,List.map_map,List.map_map];rfl
  have slots : (Upper.above zs).map Cell.point=q.revealed := by
    rw [←labels,Upper.above,Upper.aside,List.map_map,List.map_map];rfl
  change _=q.after_ ∧ _=q.after_
  simp only [List.map_append,labels,slots]
  exact ⟨(q.split splitLeft).symm,(q.split splitRight).symm⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
