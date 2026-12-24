module

public import DCH.Hull.ChartSlotSoloTopRun
import Mathlib.Tactic

/-! Continuous execution from the published root through both splices. The work and peak refer to exactly the same execution as the exposed lower packet and upper publication. -/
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
variable {s : Descent.Machine} {m frame : Rows 6} {mate : ℕ → ℕ}

def trace : Descent.Program := .seq 0 firstLevel Upper.invoke

structure Trace (fork : Mounted H K d S T A B l r child leaf root)
    (x : Cell) (p : Point) (side : Bool) (outside : p∉(if side then S else T))
    (s b : Descent.Machine) (W : Rows 9) : Prop where
  records : let I := inputsAt false S T
            let output := I.report (I.replace side p [])
            ∃a J t G u M U V pre post xs y P Q L R z zs,
            ∃a₀ : Replaced fork x p side outside J a G t,
            ∃ok : Resident outside a₀ pre post xs y u M,
            Second outside ok b U V W P Q L R z zs ∧ xs.map Cell.point=output ∧
            Public (model a₀.issued outside) J G (t.reg 0) ∧
            JoinDelete.Physical.ForkPath.Packet d G output (t.reg 0) ∧
            replaceFirst.Runs s t (245*output.length+446) (s.size+2*output.length) ∧
            Patch.commit.Runs t u (168*output.length+416) t.size ∧
            Upper.invoke.Runs u b (679*output.length+1157) (u.size+6*output.length)

theorem trace_runs (fork : Mounted H K d S T A B l r child leaf root)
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
      Merger.LegalReplace I side p [] ∧ Trace fork x p side outside s b W ∧
      price+credit I' ≤ credit I + 2021*(1+([] : List Point).length+L.length) := by
  obtain ⟨u,z,M,f,a,J,t,G,r,run,mid,keep,live,legal,pub,packet,budget,replace_,commit,
    pre,post,xs,y,ok⟩ := firstLevel_runs fork src lhs rhs source single outside hx pt ready closed arg header slot
  obtain ⟨b,k,U,V,W,next,invoke,end_,more,final_,P,Q,L,R,v,zs,actual⟩ :=
    ok.run outside hx pt mid live
  have eq : inputsAt false S T = (model r.issued outside).input := r.issued.input
  have order : xs.map Cell.point=(inputsAt false S T).report ((inputsAt false S T).replace side p []) := by
    rw [ok.ordered,eq];exact (Descent.report_single r.issued.visible).symm
  have len := congrArg List.length order
  rw [List.length_map] at len
  rw [len] at invoke
  have total := Routine.seq_runs 0 run invoke
  have capacity := run.output_size
  dsimp only
  refine ⟨b,k,W,next,total.mono (by omega) (by omega),end_,keep.trans more,final_,legal,
    ⟨a,J,t,G,u,M,U,V,pre,post,xs,y,P,Q,L,R,v,zs,r,ok,actual,order,pub,packet,replace_,commit,invoke⟩,?_⟩
  simp only [List.length_nil] at budget ⊢
  omega

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
