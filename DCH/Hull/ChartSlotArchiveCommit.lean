module

public import DCH.Hull.ChartSlotArchiveProcess
public import DCH.Hull.ChartSlotInsertPhysical
import Mathlib.Tactic

/-! Write the newly joined root to its selected slot and keep the unpromoted archived trees. -/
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


namespace Historical
variable {past : Archived rep j} {v : Tagged hs hp j} {p : Point}

def selected (v : Tagged hs hp j) (p : Point) (big room fresh_) :=
  (Slot.tagged_choice v p big room fresh_).choose

def after (v : Tagged hs hp j) (past : Archived rep j) (p : Point) (big room fresh_) :=
  advance v past p (selected v p big room fresh_)

variable {K : Rows 9} {k : Rows 6} {e : Slot.Table (epochHeight j)}
  {r : Route (epochHeight j)} {s t : Host 24}

theorem selected_eq (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (pick : retired v++v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free) :
    selected v p big room fresh_=r :=
  (List.cons.inj ((Slot.tagged_choice v p big room fresh_).choose_spec.2.1.symm.trans pick)).1

theorem commit (p : Point) (big room fresh_)
    (ok : Occupied v d db ids s m w frame H mate)
    (prior : ArchivedForest v past d db m H) (new_ : Fresh v past p)
    (commit_ : Committed v (v.add p big room fresh_).ret db e js m k r
      (s.reg ∘ reg) (t.reg ∘ reg))
    (away : FrameChange m k H K) (safe : Shield H K)
    (live : PointsTo d H (s.reg 16) ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get r))
    (out : Rooted hs m.keys d H (s.reg 16) (promoted v past p)) :
    ArchivedForest (v.add p big room fresh_).ret (after v past p big room fresh_) d e k K := by
  rw [after,selected_eq v p big room fresh_ commit_.carried]
  refine ⟨advance_ok ok.state prior.1 new_ big room fresh_ commit_.carried commit_.ranks
    (shared_hull live out),?_⟩
  obtain ⟨_,_,rest⟩ := added_shape v p big room fresh_ ok.state commit_.carried
  intro u hit
  unfold advance
  by_cases same : u=r
  · subst u
    rw [Function.update_self,commit_.roots]
    exact out.commit ok.rank away safe
  obtain ⟨old,_⟩ := rest u hit same
  rw [Function.update_of_ne same,commit_.kept _ (ok.state.ready.rank.names _ old) same]
  exact (prior.2 _ old).commit ok.rank away safe

set_option maxRecDepth 4096 in
theorem insert_ready_runs_routed (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Host 24) (x : Extra)
    (ok : Occupied v d db ids s m w frame H mate)
    (prior : ArchivedForest v past d db m H) (new_ : Fresh v past p)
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
      db.Extends e ∧ ArchivedForest b (after v past p big room fresh_) d' e k K ∧ (∀a,d.base a∈H.keys → d'.base a=d.base a) := by
  obtain ⟨u,z,J,uMate,r,d',go,mid_,first_,ext,rank,state,pick,_,out,tree,queue,prior_,roots,bases⟩ :=
    Historical.process_runs v p big room fresh_ s x ok.start ok.state ok.rank prior new_ leaf ok.roots
  obtain ⟨t,y,K,next,k,e,js,a,last,finish,second,away,safe,post⟩ :=
    packed_schedule v p big room fresh_ u mid_ state rank
  have eq : r=a := (List.cons.inj (pick.symm.trans post.carried)).1
  subst a
  have interim : Occupied v d' db ids u m z frame J uMate :=
    ⟨mid_,state,rank,roots,ok.empty⟩
  have all_ := next_roots p big room fresh_ interim post away safe out
  have nonempty := (added_shape v p big room fresh_ state pick).2.1
  have both := Routine.seq_runs 0 go ((compile Lift.schedule).bank_runs (Lift.saved s) last)
  have cmd : t.reg 19=u.reg 19 := post.saved 3
  refine ⟨t,k,y,K,next,d',e,js,both.mono (by omega) ?_,⟨finish,post.state,away.tracks,
    fun i hi => (all_ i hi).1,fun i hi => (all_ i hi).2⟩,first_.trans second,
    (fun _ q => safe.located (q.more ext)),⟨⟨r,post.carried,post.pointer⟩,⟨J,ext,away,safe⟩,
      fun _ same => (List.cons.inj (post.carried.symm.trans same)).1 ▸ post.kept⟩,?_,
    post.extends_,commit p big room fresh_ interim prior_ new_ post away safe out tree,bases⟩
  · have size := go.output_size
    change u.size≤_ at size
    omega
  · rw [cmd];exact safe.commands queue nonempty



end Historical
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
