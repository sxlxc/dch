module

public import DCH.Hull.ChartSlotSoloTopCarry
import Mathlib.Tactic

/-! The entire counted lower list, including every promotion in the new interval, and each parent, handle, and downward pointer survive the second call. -/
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

theorem Resident.noCollision (ok : Resident outside res pre post xs y u M) :
    let c := fork.fork.upperCache
    (Upper.scope child (pre++xs++post)).Disjoint
      (Upper.footprint root c.l fork.fork.upper c.a) := by
  let c := fork.fork.upperCache
  have old {i} (hi : i∈Upper.scope c.l c.a) : i∈c.rows := by
    rcases List.mem_cons.mp hi with rfl|h
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ List.mem_cons_self))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ h))
  dsimp only
  intro i low high
  have near : i∈Upper.scope child fork.fork.lower ∨ i∈xs.map Cell.addr := by
    rw [ok.split_]
    simp only [Upper.scope,List.mem_cons,List.map_append,List.map_cons,List.mem_append] at low ⊢
    tauto
  rcases near with before|fresh
  · rcases List.mem_append.mp high with top|left
    · rcases List.mem_cons.mp top with eq|hit
      · subst i
        rcases List.mem_cons.mp before with e|lo
        · exact (List.nodup_cons.mp fork.fork.ownsNodes.1).1 (by simp [e])
        exact fork.fork.headerApart List.mem_cons_self
          (by rw [List.map_append];exact List.mem_append_left _ lo)
      rcases List.mem_cons.mp before with eq|lo
      · subst i
        exact fork.fork.headerApart (.tail _ List.mem_cons_self)
          (by rw [List.map_append];exact List.mem_append_right _ hit)
      exact fork.fork.disjointLevels lo hit
    rcases List.mem_cons.mp before with eq|lo
    · subst i
      have no (j) (h : FingerTree.Code.read M child 2=some (.ptr j)) : False := by
        rw [ok.patch.count] at h;cases h
      rcases List.mem_cons.mp left with eq|hit
      · exact no _ ((congrArg (fun a => FingerTree.Code.read M a 2) eq).trans
          (ok.top.directory.parent false))
      obtain ⟨v,hv,addr⟩ := List.mem_map.mp hit
      obtain ⟨e,he,oc,_⟩ := ok.top.members (d:=false) hv
      exact no _ ((congrArg (fun a => FingerTree.Code.read M a 2) addr.symm).trans
        ((ok.top.refs e he).2.1 false v oc))
    exact fork.fork.cacheApart (List.mem_append_right _ (old left))
      (by rw [List.map_append];exact List.mem_append_left _ lo)
  rcases List.mem_append.mp high with top|left
  · exact disjoint outside res ok.fresh fresh (List.mem_append_right _ top)
  exact res.private_ outside ok.fresh (List.mem_append_right _ (old left)) (List.mem_append_right _ fresh)

theorem Second.lower (snd : Second outside ok b U V W P Q L R z zs) :
    Counted W child (pre++xs++post) := by
  apply snd.body.carry ⟨ok.patch.thread,ok.patch.count⟩
  rw [←snd.active,←snd.private_];exact ok.noCollision outside

theorem Second.below (snd : Second outside ok b U V W P Q L R z zs) {v}
    (hv : v∈pre++xs++post) :
    Issued (model res.issued outside) d W child v := by
  have hit : v.addr∈Upper.scope child (pre++xs++post) := .tail _ (List.mem_map_of_mem hv)
  have off := ok.noCollision outside
  dsimp only at off
  have rd := snd.body.hist v.addr (fun h => off hit (by rw [←snd.active,←snd.private_] at h;exact h)) (Upper.member ok.patch.thread hit)
  obtain ⟨stable,top,handle,i,down,base⟩ := ok.links _ hv
  exact ⟨stable,(rd _).trans top,(rd _).trans handle,i,(rd _).trans down,
    (snd.body.more (read_live base) _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans base⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
