module

public import DCH.Hull.ChartSlotInsertRoots
import Mathlib.Tactic

/-! One insertion starts and ends with a reusable rank controller on the packed heap. Register nineteen points to exactly the resulting command stream. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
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


structure Occupied (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ)
    (s : Host 24) (m w frame : Rows 6) (H : Rows 9) (mate : ℕ → ℕ) : Prop where
  start : Start s w frame H mate
  state : Blocks.State v db ids (slotBank (window s H) m) m
  rank : Over m H
  roots : ∀r∈v.data.frame.epoch.head.ranks.flatten,
    Group.Native.Live d H (content m db r) (v.data.frame.epoch.head.blocks.get r)
  empty : ∀r∈v.data.frame.epoch.head.ranks.flatten,
    Anchor m (content m db r).block (v.data.frame.epoch.head.blocks.get r)

variable {K : Rows 9} {k : Rows 6} {v : Tagged hs hp j}
  {e : Slot.Table (epochHeight j)} {r : Route (epochHeight j)} {s t : Host 24}

theorem next_roots (p : Point) (big room fresh_)
    (ok : Occupied v d db ids s m w frame H mate)
    (commit_ : Committed v (v.add p big room fresh_).ret db e js m k r
      (s.reg ∘ reg) (t.reg ∘ reg))
    (away : FrameChange m k H K) (safe : Shield H K)
    (out : PointsTo d H (s.reg 16) ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get r)) :
    let dest := (v.add p big room fresh_).ret.data.frame.epoch.head
    ∀u∈dest.ranks.flatten, Group.Native.Live d K (content k e u) (dest.blocks.get u) ∧
      Anchor k (content k e u).block (dest.blocks.get u) := by
  obtain ⟨full,_,rest⟩ := added_shape v p big room fresh_ ok.state commit_.carried
  dsimp only
  intro u hit
  by_cases same : u=r
  · subst u
    rw [commit_.roots]
    exact safe.root away out (fun empty => (full empty).elim)
  · obtain ⟨old,eq⟩ := rest u hit same
    rw [eq,commit_.kept _ (ok.state.ready.rank.names _ old) same]
    exact safe.root away (ok.roots u old) (ok.empty _ old)

def insertReady : Action32 := .seq 0 process ((compile schedule).bank 6)
def insertProgram : Action32 := .seq 0 ((compile makeLeaf).bank 6) insertReady

def Picked (a b : Tagged hs hp j) (e : Slot.Table (epochHeight j)) (slot : Word) :=
  ∃ r, (plan (degree j) a.data.frame.epoch.head.ranks).retired++
    a.data.frame.epoch.head.free=r::b.data.frame.epoch.head.free ∧ slot=.ptr (e.addr r)

/-- A promotion changes exactly one active block word. Before its final
rank writes it only extends the logical store. In particular the actual
occurrence addresses of all surviving block roots are reusable. -/
structure Routed (a b : Tagged hs hp j) (db e : Slot.Table (epochHeight j))
    (m k : Rows 6) (H K : Rows 9) (slot : Word) : Prop where
  picked : Picked a b e slot
  rows : ∃J, Extends H J ∧ FrameChange m k J K ∧ Shield J K
  preserved : ∀r, (plan (degree j) a.data.frame.epoch.head.ranks).retired++
    a.data.frame.epoch.head.free=r::b.data.frame.epoch.head.free →
    ∀u,db.Known u → u≠r → content k e u=content m db u

theorem Routed.before {a b : Tagged hs hp j} {slot : Word} {J : Rows 9}
    (routed : Routed a b db e m k J K slot) (ext : Extends H J) : Routed a b db e m k H K slot := by
  obtain ⟨L,add,saved,safe⟩ := routed.rows
  exact ⟨routed.picked,⟨L,ext.trans add,saved,safe⟩,routed.preserved⟩

set_option maxRecDepth 4096 in
theorem insert_ready_runs_routed (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Host 24) (x : Extra)
    (ok : Occupied v d db ids s m w frame H mate)
    (leaf : PointsTo d H (s.reg 22) ((BlockState.primary hs).singleton p).ret) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k y K next d' e js,
      insertReady.Runs (s.extend x) (t.extend (saved s))
        (2121*(j+1)+79828*price+429) (s.size+328*price+6) ∧
      Occupied b d' e js t k y frame K next ∧ Kept H w mate K y next ∧
      (∀a,Located d H a → Located d K a) ∧
      Routed v b db e m k H K (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ (∀a,d.base a∈H.keys → d'.base a=d.base a) := by
  obtain ⟨u,z,J,uMate,r,d',go,mid_,first_,ext,rank,state,pick,_,out,queue,roots,bases⟩ :=
    process_runs v p big room fresh_ s x ok.start ok.state ok.rank leaf ok.roots
  obtain ⟨t,y,K,next,k,e,js,a,last,finish,second,away,safe,post⟩ :=
    packed_schedule v p big room fresh_ u mid_ state rank
  have eq : r=a := (List.cons.inj (pick.symm.trans post.carried)).1
  subst a
  have interim : Occupied v d' db ids u m z frame J uMate :=
    ⟨mid_,state,rank,roots,ok.empty⟩
  have all_ := next_roots p big room fresh_ interim post away safe out
  have nonempty := (added_shape v p big room fresh_ state pick).2.1
  have both := Routine.seq_runs 0 go ((compile schedule).bank_runs (saved s) last)
  have cmd : t.reg 19=u.reg 19 := post.saved 3
  refine ⟨t,k,y,K,next,d',e,js,both.mono (by omega) ?_,⟨finish,post.state,away.tracks,
    fun i hi => (all_ i hi).1,fun i hi => (all_ i hi).2⟩,first_.trans second,
    (fun _ q => safe.located (q.more ext)),⟨⟨r,post.carried,post.pointer⟩,⟨J,ext,away,safe⟩,
      fun _ same => (List.cons.inj (post.carried.symm.trans same)).1 ▸ post.kept⟩,?_,
    post.extends_,bases⟩
  · have size := go.output_size
    change u.size≤_ at size
    omega
  · rw [cmd];exact safe.commands queue nonempty

set_option maxRecDepth 4096 in
theorem insert_ready_runs_selected (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Host 24) (x : Extra)
    (ok : Occupied v d db ids s m w frame H mate)
    (leaf : PointsTo d H (s.reg 22) ((BlockState.primary hs).singleton p).ret) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k y K next d' e js,
      insertReady.Runs (s.extend x) (t.extend (saved s))
        (2121*(j+1)+79828*price+429) (s.size+328*price+6) ∧
      Occupied b d' e js t k y frame K next ∧ Kept H w mate K y next ∧
      (∀a,Located d H a → Located d K a) ∧
      Picked v b e (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ (∀a,d.base a∈H.keys → d'.base a=d.base a) := by
  obtain ⟨t,k,y,K,next,d',e,js,run,finish,keep,loc,selection,rest⟩ :=
    insert_ready_runs_routed v p big room fresh_ s x ok leaf
  exact ⟨t,k,y,K,next,d',e,js,run,finish,keep,loc,selection.picked,rest⟩

set_option maxRecDepth 4096 in
theorem insert_ready_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Host 24) (x : Extra)
    (ok : Occupied v d db ids s m w frame H mate)
    (leaf : PointsTo d H (s.reg 22) ((BlockState.primary hs).singleton p).ret) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k y K next d' e js,
      insertReady.Runs (s.extend x) (t.extend (saved s))
        (2121*(j+1)+79828*price+429) (s.size+328*price+6) ∧
      Occupied b d' e js t k y frame K next ∧ Kept H w mate K y next ∧
      (∀a,Located d H a → Located d K a) ∧
      Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ (∀a,d.base a∈H.keys → d'.base a=d.base a) := by
  obtain ⟨t,k,z,K,next,d',e,js,run,fin,more,hold,_,rem⟩ :=
    insert_ready_runs_selected v p big room fresh_ s x ok leaf
  exact ⟨t,k,z,K,next,d',e,js,run,fin,more,hold,rem⟩

set_option maxRecDepth 4096 in
/-- The caller supplies the point in ports zero and one. The command
queue returns in port nineteen. Ports five, ten, twelve through fourteen
and the packed allocation spine are ready for the next call. -/
theorem packed_insert (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Engine) (ok : Occupied v d db ids s.base m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      insertProgram.Runs s t (2121*(j+1)+79828*price+647) (s.size+328*price+12) ∧
      Occupied b d' e js t.base k z frame K next ∧
      Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ Located d' K p ∧
      (∀a,a≠p → d.base a∈H.keys → d'.base a=d.base a) := by
  let input : Host 24 := s.base
  obtain ⟨u,y_,J,uMate,r,base,occ,run,mid_,_,ext,_,data_,root,_,_,same⟩ :=
    packed_leaf input p x y ok.start
  let dir := withLeaf d p r base occ
  obtain ⟨state,leaf,roots⟩ := leaf_state v p fresh_ input u J r base occ
    ok.state ok.roots ext data_ root same
  have created : Occupied v dir db ids u m y_ frame J uMate :=
    ⟨mid_,state,ok.rank.more ext,roots,ok.empty⟩
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,_,_,commands,more,held⟩ :=
    insert_ready_runs v p big room fresh_ u s.extra created leaf
  have bank := (compile makeLeaf).bank_runs s.extra run
  change ((compile makeLeaf).bank 6).Runs (s.base.extend s.extra)
    (u.extend (Store.extra (R:=26) s)) 217 (s.size+6) at bank
  rw [Store.extend_base] at bank
  have both := Routine.seq_runs 0 bank go
  have initial : Group.Native.Commands d' K (t.reg 19)
      (([],[p])::(v.data.frame.add p big room fresh_).data.primary.births.map changeOf) := commands
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,stream,_⟩,_⟩ := initial
  obtain ⟨_,_,_,_,_,found,_⟩ := stream
  refine ⟨t.extend (saved u),k,z,K,next,d',e,js,both.mono (by omega) ?_,?_,
    commands,more,found,?_⟩
  · have bound := run.output_size
    change u.size≤s.size+6 at bound
    omega
  · rw [Store.base_extend];exact finish
  · intro a ne hit
    have eq : dir.base a=d.base a := Function.update_of_ne ne ..
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (show d.base a∈H from hit)
    apply Eq.trans (held a _) eq
    rw [eq];exact Finmap.mem_of_lookup_eq_some (ext _ _ rd)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
