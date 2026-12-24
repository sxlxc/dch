module

public import DCH.Hull.ChartSlotSoloPatchResident
import Mathlib.Tactic

/-! A single six-field trace starts at the upper occurrence, descends through both levels, deletes the singleton, calls the lower merger and publishes its report. Space increases only by the paired records of that report. -/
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
variable {s t : Descent.Machine} {m frame : Rows 6} {mate : ℕ → ℕ} {G : Rows 9}

theorem publish (res : Replaced fork x p side outside J a G t)
    (src : Children H d S T l r A B) (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready t G mate m frame) (closed : Lift.Closed G) :
    let L := (model res.issued outside).revealed
    ∃u k M next,Patch.commit.Runs t u (168*L.length+416) t.size ∧
      Descent.Ready u M next k frame ∧ Lift.Kept G m mate M k next ∧ Lift.Closed M ∧
      ∃pre post xs y,Resident outside res pre post xs y u M := by
  obtain ⟨y,hy,point,slot,header⟩ := chosen res.issued hx pt
  obtain ⟨pre,post,split_⟩ := List.append_of_mem hy
  obtain ⟨xs,head,chain,order,_,issued,attached⟩ := res.result.output.contents
  have data := (res.level outside).1
  rw [split_] at data
  have apart := disjoint outside res (xs:=xs) (fun z hz => (issued z hz).1)
  rw [split_] at apart
  obtain ⟨u,k,M,next,run,finish,kept,live,upd,ports⟩ :=
    Patch.commit_runs ready closed data chain (fun z hz => ⟨_,(issued z hz).2.handle⟩)
      (fun _ fresh hit => apart fresh (List.mem_append_left _ hit))
      (res.registers.slot.trans slot) (res.registers.parent.trans header) head
  have length := congrArg List.length order
  rw [List.length_map] at length
  rw [length] at run
  exact ⟨u,k,M,next,run,finish,kept,live,pre,post,xs,y,
    resident outside res src split_ point chain order issued attached upd ports⟩

def firstLevel : Descent.Program := .seq 0 replaceFirst Patch.commit

theorem firstLevel_runs (fork : Mounted H K d S T A B l r child leaf root)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (source : Wire.Solo H d A B l r p side) (single : (if side then T else S)={p})
    (outside : p∉(if side then S else T)) (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready s K mate m frame) (closed : Lift.Closed K)
    (arg : s.reg 0=.ptr (d.base p)) (header : s.reg 1=.ptr root) (slot : s.reg 2=.ptr x.addr) :
    let I := inputsAt false S T
    let I' := I.replace side p []
    let L := I.report I'
    let price := 413*L.length+863
    ∃u k M next a J t G,∃r : Replaced fork x p side outside J a G t,
      firstLevel.Runs s u price (s.size+2*L.length) ∧
      Descent.Ready u M next k frame ∧ Lift.Kept K m mate M k next ∧ Lift.Closed M ∧
      Merger.LegalReplace I side p [] ∧ Public (model r.issued outside) J G (t.reg 0) ∧
      JoinDelete.Physical.ForkPath.Packet d G L (t.reg 0) ∧
      price+credit I' ≤ credit I + 863*(1+([] : List Point).length+L.length) ∧
      replaceFirst.Runs s t (245*L.length+446) (s.size+2*L.length) ∧
      Patch.commit.Runs t u (168*L.length+416) t.size ∧
      ∃pre post xs y,Resident outside r pre post xs y u M := by
  obtain ⟨t,z,G,f,a,J,r,run,mid,keep,live,legal,_,pub,packet,budget,_⟩ :=
    accounted fork src lhs rhs source single outside hx pt ready closed arg header slot
  obtain ⟨u,k,M,next,invoke,end_,more,final_,actual⟩ := publish outside r src hx pt mid live
  have eq : inputsAt false S T = (model r.issued outside).input := r.issued.input
  have order : (inputsAt false S T).report ((inputsAt false S T).replace side p [])=
      (model r.issued outside).revealed := by
    rw [eq];exact Descent.report_single r.issued.visible
  rw [←order] at invoke
  have total := Routine.seq_runs 0 run invoke
  have capacity := run.output_size
  dsimp only
  refine ⟨u,k,M,next,a,J,t,G,r,total.mono (by omega) (by omega),
    end_,keep.trans more,final_,legal,pub,packet,?_,run,invoke,actual⟩
  simp only [List.length_nil] at budget ⊢
  omega

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
