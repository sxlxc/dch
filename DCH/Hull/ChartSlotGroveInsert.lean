module

public import DCH.Hull.ChartSlotGroveProcess
public import DCH.Hull.ChartSlotInsertPhysical
import Mathlib.Tactic

/-! All occupied slots have represented recursive trees after rank installation, including the replaced slot itself. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

variable {K : Rows 9} {k : Rows 6} {v : Tagged hs hp j}
  {e : Slot.Table (epochHeight j)} {r : Route (epochHeight j)} {s t : Host 24}

theorem commit_cover (p : Point) (big room fresh_)
    (ok : Occupied v d db ids s m w frame H mate)
    (prior : Cover v d db m H)
    (commit_ : Committed v (v.add p big room fresh_).ret db e js m k r
      (s.reg ∘ reg) (t.reg ∘ reg))
    (away : FrameChange m k H K) (safe : Shield H K)
    (out : Rooted hs m.keys d H (s.reg 16) ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get r)) :
    Cover (v.add p big room fresh_).ret d e k K := by
  obtain ⟨_,_,rest⟩ := added_shape v p big room fresh_ ok.state commit_.carried
  intro u hit
  by_cases same : u=r
  · subst u
    rw [commit_.roots]
    exact out.commit ok.rank away safe
  · obtain ⟨old,eq⟩ := rest u hit same
    rw [eq,commit_.kept _ (ok.state.ready.rank.names _ old) same]
    exact (prior _ old).commit ok.rank away safe

set_option maxRecDepth 4096 in
theorem insert_ready_runs_routed (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Host 24) (x : Extra)
    (ok : Occupied v d db ids s m w frame H mate)
    (prior : Cover v d db m H)
    (leaf : Rooted hs m.keys d H (s.reg 22) ((BlockState.primary hs).singleton p).ret) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k y K next d' e js,
      insertReady.Runs (s.extend x) (t.extend (Lift.saved s))
        (2121*(j+1)+79828*price+429) (s.size+328*price+6) ∧
      Occupied b d' e js t k y frame K next ∧ Kept H w mate K y next ∧
      (∀a,Located d H a → Located d K a) ∧
      Routed v b db e m k H K (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ Cover b d' e k K ∧ (∀a,d.base a∈H.keys → d'.base a=d.base a) := by
  obtain ⟨u,z,J,uMate,r,d',go,mid_,first_,ext,rank,state,pick,_,out,queue,roots,bases⟩ :=
    Grove.process_runs v p big room fresh_ s x ok.start ok.state ok.rank leaf prior
  obtain ⟨t,y,K,next,k,e,js,a,last,finish,second,away,safe,post⟩ :=
    packed_schedule v p big room fresh_ u mid_ state rank
  have eq : r=a := (List.cons.inj (pick.symm.trans post.carried)).1
  subst a
  have interim : Occupied v d' db ids u m z frame J uMate :=
    ⟨mid_,state,rank,fun _ h => (roots _ h).visible,ok.empty⟩
  have all_ := next_roots p big room fresh_ interim post away safe out.visible
  have nonempty := (added_shape v p big room fresh_ state pick).2.1
  have both := Routine.seq_runs 0 go ((compile schedule).bank_runs (Lift.saved s) last)
  have cmd : t.reg 19=u.reg 19 := post.saved 3
  refine ⟨t,k,y,K,next,d',e,js,both.mono (by omega) ?_,⟨finish,post.state,away.tracks,
    fun i hi => (all_ i hi).1,fun i hi => (all_ i hi).2⟩,first_.trans second,
    (fun _ q => safe.located (q.more ext)),⟨⟨r,post.carried,post.pointer⟩,⟨J,ext,away,safe⟩,
      fun _ same => (List.cons.inj (post.carried.symm.trans same)).1 ▸ post.kept⟩,?_,
    post.extends_,commit_cover p big room fresh_ interim roots post away safe out,bases⟩
  · have size := go.output_size
    change u.size≤_ at size
    omega
  · rw [cmd];exact safe.commands queue nonempty



end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
