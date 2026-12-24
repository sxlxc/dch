module

public import DCH.Hull.ChartSlotSoloPublic
public import DCH.Hull.ChartSlotSoloUpper
import Mathlib.Tactic

/-! For a singleton deletion all hidden sibling vertices become visible. The decrease in their count pays for the complete output walk. The packed call also satisfies the output-sensitive bound independently of this credit. -/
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

def credit (I : Merger.Inputs) := 245*(I.left.length+I.right.length-I.visible.length)

theorem Model.credit_eq (q : Model) :
    credit q.input=245*q.revealed.length ∧ credit q.output=0 := by
  have hit : q.p∈q.before := q.hit
  obtain ⟨L,R,src⟩ := List.append_of_mem hit
  have after_ := q.split src
  have length : q.input.left.length+q.input.right.length=1+q.after_.length := by
    cases eq : q.right <;>
      simp [input,Descent.input,inputsAt,eq,Kinetic.BlockState.singleton_chain,Model.after_,Nat.add_comm]
  have empty : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr (fun a ha =>
    Finset.notMem_empty a (upperVertices_subset _ (mem_upperChain.mp ha)))
  have now : q.output.left.length+q.output.right.length=q.after_.length := by
    cases eq : q.right <;> simp [output,inputsAt,eq,empty,Model.after_]
  rw [credit,credit,length,now,q.visible,q.shown,src,after_]
  simp only [List.length_append,List.length_cons]
  omega

theorem decrease (q : Model) :
    let I := q.input
    let I' := q.input.replace q.right q.p []
    let work := 245*(I.report I').length+446
    work+credit I' = credit I +446 ∧
      work+credit I' ≤ credit I +446*(1+([] : List Point).length+(I.report I').length) := by
  dsimp only
  rw [q.replacement,q.report,q.credit_eq.1,q.credit_eq.2]
  omega

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {s : Descent.Machine} {m frame : Rows 6} {mate : ℕ → ℕ}

theorem accounted (fork : Mounted H K d S T A B l r child leaf root)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (source : Wire.Solo H d A B l r p side) (single : (if side then T else S)={p})
    (outside : p∉(if side then S else T)) (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready s K mate m frame) (closed : Lift.Closed K)
    (arg : s.reg 0=.ptr (d.base p)) (header : s.reg 1=.ptr root) (slot : s.reg 2=.ptr x.addr) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 245*L.length+446
    ∃t k G next a J,∃r : Replaced fork x p side outside J a G t,
      let q := model r.issued outside
      replaceFirst.Runs s t price (s.size+2*L.length) ∧
      Descent.Ready t G next k frame ∧ Lift.Kept K m mate G k next ∧ Lift.Closed G ∧
      Merger.LegalReplace I side p [] ∧ q.Next G ∧ Public q J G (t.reg 0) ∧
      JoinDelete.Physical.ForkPath.Packet d G L (t.reg 0) ∧
      price+credit I' ≤ credit I + 446*(1+([] : List Point).length+L.length) ∧
      (let c := fork.fork.upperCache
       Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,G⟩
         (inputsAt false (S∪T) ∅) fork.fork.topDir c.l c.r c.a c.b c.entries) := by
  obtain ⟨t,k,G,next,a,J,run,done_,keep,live,r,_,_,legal,packet⟩ :=
    replaceFirst_runs fork src lhs rhs source single outside hx pt ready closed arg header slot
  refine ⟨t,k,G,next,a,J,r,run,done_,keep,live,legal,r.result.next,
    r.result.public_ (initial _ _),packet,?_,r.upper⟩
  have eq : inputsAt false S T = (model r.issued outside).input := r.issued.input
  rw [eq]
  exact (decrease _).2

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
