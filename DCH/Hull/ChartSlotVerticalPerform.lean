module

public import DCH.Hull.ChartSlotVerticalResume
import Mathlib.Tactic

/-! One forward execution saves the old occurrence, descends to its terminal, performs the counted cut and recovers exactly the first waiting caller if one exists. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open Merger.Physical (Cell Base)
variable {p : Point} {d : JoinDelete.Physical.Directory}

def save : Fragment := assign (.copy 2 11)
def perform : Program :=
  .seq 0 (save.code 0) (.seq 0 program (.seq 0 leafCode resume))

structure Sent (d : JoinDelete.Physical.Directory) (p : Point)
    (H K : Rows 9) (node i n : ℕ) (t : Machine) : Prop where
  saved : t.reg 11=.ptr i
  closed : Lift.Closed H → Lift.Closed K
  keeps : ∀a b i,Occurrence H a b i → Occurrence K a b i
  result : ∃J leaf last u,Backlinks H J n ∧ Installed J (d.base p) node i n leaf last ∧
      Popped d p J K node i n leaf last u ∧ Resume K u t (d.base p) node i n leaf last ∧ Written H J i n

theorem perform_runs (ok : Ready s H mate m frame)
    (path : Vertical H (d.base p) node i n)
    (located : ∃v,H.lookup (d.base p)=some v ∧ v 0=.scalar p.1 ∧ v 1=.scalar p.2)
    (arg : s.reg 0=.ptr (d.base p)) (root : s.reg 1=.ptr node) (slot : s.reg 2=.ptr i) :
    ∃t k K,perform.Runs s t (15*n+51) s.size ∧ Ready t K mate k frame ∧
      Kept H m mate K k mate ∧ Sent d p H K node i n t ∧
      ∀r : Fin 37, (r=5 ∨ r=8 ∨ r=10 ∨ 12≤r.val) → t.reg r=s.reg r := by
  let a := s.put 11 (s.reg 2)
  have init : save.exec s=some a := rfl
  have first : Ready a H mate m frame := ⟨ok.heap,ok.dis,ok.packed_,ok.release⟩
  obtain ⟨b,y,J,leaf,last,run₁,hold,done_,keep₁,changed,installed,search,nil_,closed,written⟩ :=
    program_runs path first arg root slot
  have src : Base J ⟨last,d.base p,p⟩ := by
    obtain ⟨v,hit,x,y⟩ := located
    have at_ : FingerTree.Code.read J (d.base p) 0=some (.scalar p.1) :=
      (changed.same _ _ (by decide)).trans (Option.map_eq_some_iff.mpr ⟨_,hit,x⟩)
    obtain ⟨row,rd,num⟩ := Option.map_eq_some_iff.mp at_
    refine ⟨_,rd,num,?_⟩
    simpa [FingerTree.Code.read,rd,hit,y] using changed.same (d.base p) 1 (by decide)
  obtain ⟨c,k,K,run₂,ready,keep₂,out,held⟩ := cut_runs done_ installed search nil_ src
  have saved : c.reg 11=.ptr i := (held 11 (by decide) (by decide) (by decide)).trans
    ((hold 11 (by decide)).trans (show a.reg 11=.ptr i from slot))
  obtain ⟨t,run₃,finish,sent,save_⟩ := resume_runs ready installed out saved
  have all_ := Routine.seq_runs 0 (save.sound 0 init).1
    (Routine.seq_runs 0 run₁ (Routine.seq_runs 0 run₂ run₃))
  refine ⟨t,k,K,all_.mono ?_ ?_,finish,keep₁.trans keep₂,
    ⟨(save_ 11 (by decide) (by decide)).trans saved,out.closed ∘ closed,
      fun _ _ _ old => out.occ _ _ _ (changed.occ old),J,leaf,last,c,changed,installed,out,sent,written⟩,?_⟩
  · have cs : save.cost=1 := rfl
    omega
  · have cap₁ : b.size≤s.size := run₁.output_size
    have cap₂ := run₂.output_size
    change max s.size (max s.size (max b.size c.size))≤s.size
    omega
  · intro r hr
    rw [save_ r (by omega) (by omega),held r (by omega) (by omega) (by omega),hold r (by omega)]
    exact Function.update_of_ne (show r≠11 by omega) ..

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
