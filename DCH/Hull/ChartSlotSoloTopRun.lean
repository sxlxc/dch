module

public import DCH.Hull.ChartSlotSoloTopBank
import Mathlib.Tactic

/-! The input chain and active slots from the original join suffice for the upper program. No independent execution or search premise is needed. -/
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
open Upper (Original scope)

theorem Resident.apart (ok : Resident outside res pre post xs y u M) :
    let c := fork.fork.upperCache
    (scope root fork.fork.upper).Disjoint (scope c.l c.a) := by
  let c := fork.fork.upperCache
  have top := ok.top
  have old {i} (hi : i∈scope c.l c.a) : i∈c.rows := by
    rcases List.mem_cons.mp hi with rfl|h
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ List.mem_cons_self))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ h))
  dsimp only
  intro i inTop inSource
  rcases List.mem_cons.mp inTop with eq|slot
  · subst i
    have pointer (j) (edge : FingerTree.Code.read M root 2=some (.ptr j)) : False := by
      rw [ok.above.count] at edge;cases edge
    rcases List.mem_cons.mp inSource with eq|hit
    · apply pointer fork.fork.topDir
      exact (congrArg (fun n => FingerTree.Code.read M n 2) eq).trans (top.directory.parent false)
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    obtain ⟨e,he,owns,_⟩ := top.members (d:=false) hv
    apply pointer e.addr
    exact (congrArg (fun n => FingerTree.Code.read M n 2) eq.symm).trans ((top.refs e he).2.1 false v owns)
  exact fork.fork.cacheApart (List.mem_append_right _ (old inSource))
    (by rw [List.map_append];exact List.mem_append_right _ slot)

structure Second (ok : Resident outside res pre post xs y u M)
    (b : Descent.Machine) (U V W : Rows 9) (P Q L R : List Cell)
    (z : Cell) (zs : List Upper.Promotion) : Prop where
  pivot : z.point=p
  active : fork.fork.upper=P++x::Q
  private_ : fork.fork.upperCache.a=L++z::R
  body : Upper.Passed M U V W root fork.fork.topDir fork.fork.upperCache.l P Q L R x z xs zs
  output : Upper.Returned u b root x.addr Q zs

theorem Resident.run (ok : Resident outside res pre post xs y u M)
    (hx : x∈fork.fork.upper) (pt : x.point=p)
    {m frame : Rows 6} {mate : ℕ → ℕ}
    (ready : Descent.Ready u M mate m frame) (closed : Lift.Closed M) :
    ∃b k U V W next,Upper.invoke.Runs u b (679*xs.length+1157) (u.size+6*xs.length) ∧
      Descent.Ready b W next k frame ∧ Lift.Kept M m mate W k next ∧ Lift.Closed W ∧
      ∃P Q L R z zs,Second outside ok b U V W P Q L R z zs := by
  obtain ⟨z,hz,point,site⟩ := ok.contact outside hx pt
  obtain ⟨arg,parent,_⟩ := ok.selected outside hx pt
  obtain ⟨P,Q,active⟩ := List.append_of_mem hx
  obtain ⟨L,R,private_⟩ := List.append_of_mem hz
  have top := ok.top.roots.leftSource
  have original : Original M root fork.fork.upperCache.l P Q L R x z := by
    rw [Upper.Original,←active,←private_]
    exact ⟨ok.above,top,ok.apart outside⟩
  obtain ⟨b,k,U,V,W,next,zs,run,done_,keep,live,passed,returned⟩ := Upper.invoke_runs
    ready closed (Upper.interval ok.patch) ok.patch.thread site original arg ok.ports.stop parent
  exact ⟨b,k,U,V,W,next,run,done_,keep,live,P,Q,L,R,z,zs,point,active,private_,passed,returned⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
