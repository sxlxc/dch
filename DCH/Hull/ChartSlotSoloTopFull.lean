module

public import DCH.Hull.ChartSlotSoloTopAccepted
import Mathlib.Tactic

/-! The cost of the two-level call is exact up to the overhead of 2021 instructions. One hidden-vertex credit per promotion pays for all walks, including both source and active publications and the six-field heap simulation. -/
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
variable {s : Descent.Machine} {m frame : Rows 6} {mate : ℕ → ℕ}

def potential (I : Merger.Inputs) :=
  1092*(I.left.length+I.right.length-I.visible.length)

theorem spent (q : Model) :
    potential q.input=1092*q.revealed.length ∧ potential q.output=0 := by
  have h := q.credit_eq
  unfold credit at h
  unfold potential;omega

theorem represented_runs (fork : Mounted H K d S T A B l r child leaf root)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (source : Wire.Solo H d A B l r p side) (single : (if side then T else S)={p})
    (outside : p∉(if side then S else T)) (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready s K mate m frame) (closed : Lift.Closed K)
    (arg : s.reg 0=.ptr (d.base p)) (header : s.reg 1=.ptr root) (slot : s.reg 2=.ptr x.addr) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 1092*L.length+2021
    ∃b k W next,trace.Runs s b price (s.size+8*L.length) ∧
      Descent.Ready b W next k frame ∧ Lift.Kept K m mate W k next ∧ Lift.Closed W ∧
      Merger.LegalReplace I side p [] ∧ Accepted fork s x p side outside b W ∧
      price+potential I'=potential I + 2021 ∧
      price+potential I' ≤ potential I + 2021*(1+([] : List Point).length+L.length) := by
  obtain ⟨b,k,W,next,run,end_,keep,live,legal,path,_⟩ :=
    trace_runs fork src lhs rhs source single outside hx pt ready closed arg header slot
  have actual := path.accept outside src single pt
  obtain ⟨a,J,t,G,u,M,U,V,pre,post,xs,y,P,Q,L,R,z,zs,r,_⟩ := path.records
  let q := model r.issued outside
  have eq : inputsAt false S T=q.input := r.issued.input
  have updated : q.input.replace side p []=q.output := q.replacement
  dsimp only
  refine ⟨b,k,W,next,run,end_,keep,live,legal,actual,?_⟩
  rw [eq,updated,q.report,(spent q).1,(spent q).2]
  omega

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
