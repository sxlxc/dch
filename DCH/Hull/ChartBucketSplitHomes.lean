module

public import DCH.Hull.ChartBucketInstall
public import DCH.Parametric.BucketHomes
public import DCH.Parametric.BucketPacketSweep
import Mathlib.Tactic

/-! Execute the canonical half of a resident split. The program reads
the affected page from the historical event, walks its incidence ring,
reclassifies the saved descriptors, and reclaims the snapshot. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native (LinksChange snapshotFrom snapshotFrom_runs release release_packet swept_links)
open BucketMemory.Native.Historical (gather lift lift_runs returned returned_in returned_out archive EventAt)
open Registry.Native (Entry front)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical
local notation "pin" => NavigationRoute.port

abbrev Event := Sentinels.Symbolic.Event

def classified (c : Config) (epoch : Epoch) (ev : Event) : Epoch :=
  let z := Sentinels.Symbolic.splitHomes (Sentinels.Symbolic.powers c.tag) epoch.bounds ev epoch.db.links
  {epoch with db := {epoch.db with links := z.ret.data}}

def collect : Program := lift (snapshotFrom .canonical) (by decide)
def save : Code := assign (.copy (pin 39) (pin 44))
def begin_ : Program := .seq (pin 46) (save.code (pin 46)) BucketMemory.Native.Historical.init
def scan : Program := .seq (pin 46) begin_ BucketMemory.Native.Historical.loop
def sweep : Program := lift release (by decide)
def homes : Program := .seq (pin 46) collect (.seq (pin 46) scan sweep)
def unit (N : ℕ) := 2*N+180
def homesCost (N n : ℕ) := (unit N+21)*n+30

theorem begin_runs (s : Full) (entries : List Entry) (ptr : s.reg (pin 39)=front entries) :
    ∃t,begin_.Runs s t 6 s.size ∧ t.heap=s.heap ∧
      BucketMemory.Native.Walk.ready (BucketMemory.Native.Historical.lower t) entries ∧
      t.reg (pin 44)=front entries ∧ t.reg (pin 20)=s.reg (pin 20) := by
  let u := s.put (pin 44) (s.reg (pin 39))
  have save_ : save.exec s=some u := rfl
  let f := (show 43≤47 by decide)
  let a := gather f u
  let v := a.put 42 .nil
  let z := ResidentCommands.marked v
  have test : ResidentCommands.init.exec a=some z := by
    change (assign (.clear 42) : ResidentCommands.Code).exec a >>= ResidentCommands.mark.exec=_
    exact ResidentCommands.mark_exec v (by simp [v,Store.put])
  have call := lift_runs (ResidentCommands.init.code 42) (fit:=f) u (ResidentCommands.init.sound 42 test).1
  let t := returned f u z
  have run := Routine.seq_runs (pin 46) (save.sound (pin 46) save_).1 call
  have low : BucketMemory.Native.Historical.lower t=z := RegisterMap.gather_store ..
  have head : a.reg 39=front entries := by
    change u.reg (pin 39)=_
    simpa [u,Store.put,NavigationRoute.port] using ptr
  refine ⟨t,run.mono le_rfl (max_self _).le,rfl,?_,(returned_out f u z 44 (by decide)).trans ?_,?_⟩
  · rw [low]
    simp [BucketMemory.Native.Walk.ready,z,ResidentCommands.marked,v,Store.put,head]
  · simp [u,Store.put,ptr]
  · have inside : t.reg (pin 20)=z.reg 20 := returned_in f u z 20
    rw [inside,show z.reg 20=u.reg (pin 20) from rfl]
    simp [u,Store.put,NavigationRoute.port]

variable {c : Config} {q : Rows 6} {fb : Row} {m : Fleet} {epoch : Epoch} {a : ℕ} {ev : Event}

def Stored (c : Config) (h : Rows 6) (fb : Row) (ev : Event) (a : ℕ) :=
  EventAt c.registry c.page fb c.tag (archive c.registry h) (Sentinels.Symbolic.RecordKeys.Event.named c.tag ev) a

theorem homes_runs {N : ℕ} (limit : NavigationCompare.clock=N)
    (s : Full) (old : Archive c s.heap m epoch q fb) (event : Stored c s.heap fb ev a)
    (head : s.reg (pin 0)=.ptr (c.registry.nodes.address (.head ev.old)))
    (arg : s.reg (pin 20)=.ptr a) :
    let n := epoch.db.links.canonical.count ev.old
    ∃t,homes.Runs s t (homesCost N n) (s.size+n) ∧
      c.step s.heap t.heap m m (classified c epoch ev).db ∧ t.reg (pin 20)=.ptr a ∧
      archive c.registry t.heap=archive c.registry s.heap := by
  let active : c.active ev.old := (event.heads ev.old List.mem_cons_self).1
  let f := (show 45≤47 by decide)
  let ls := (Incidence.enumerate epoch.db.links.canonical ev.old).ret
  obtain ⟨book,rep,_⟩ := old.index.joint.registry.books .canonical
  have order : ls=book ev.old := (Incidence.enumerate_ok rep ev.old).1
  have len : ls.length=epoch.db.links.canonical.count ev.old := by rw [order];exact (rep.size _).symm
  obtain ⟨v,entries,copy,snap,_,cursor,kept⟩ :=
    snapshotFrom_runs .canonical (gather f s) old.index.joint active head
  have first := lift_runs (snapshotFrom .canonical) s copy
  let u := returned f s v
  have reg : u.reg (pin 39)=front entries := (returned_in f s v 39).trans cursor
  have ep : u.reg (pin 20)=.ptr a :=
    (returned_in f s v 20).trans ((kept 20 (by decide) (by decide)).trans arg)
  obtain ⟨x,init_,same,ready,save_,ep'⟩ := begin_runs u entries reg
  have preserve : BucketMemory.Native.Historical.Preserves s.heap x.heap := by
    intro i row rd
    rw [same]
    exact (snap.packet.frame i (Finmap.mem_of_lookup_eq_some rd)).trans rd
  have reads := BucketMemory.Native.Historical.archive_mono (c:=c.registry) preserve
  have ends_ (i) (hi : i∈ls) := old.split_keys i (by
    have own : epoch.db.links.canonical.owner i=some ev.old := (rep.owns _ _).mpr (order ▸ hi)
    simp [own])
  have free := snap.free.mono_right (show c.registry.areaAll ⊆ c.area m from
    fun _ hi => Finset.mem_union_right _ (Finset.mem_union_right _ hi))
  have reg_ : Registry.Native.At c.registry c.extra x.heap epoch.db.links := by rw [same];exact snap.joint.registry
  have cells : Registry.Native.Cells c.registry x.heap entries := by rw [same];exact snap.packet.body
  obtain ⟨y,move,change_,ep'',saved⟩ := BucketMemory.Native.Historical.loop_runs limit x entries ls reg_
    snap.joint.closed old.fallback
    (fun i hi => ⟨(ends_ i hi).1,(ends_ i hi).2.mono reads⟩) (event.mono reads) (ep'.trans ep)
    cells ready snap.order free
  have updates := change_
  rw [same] at updates
  obtain ⟨archive_,net⟩ := swept_links snap updates
  obtain ⟨z,drop,heap,back⟩ := release_packet (gather f y) archive_ (saved.trans save_)
  have end_ := lift_runs release y drop
  let t := returned f y z
  have tr := Routine.seq_runs (pin 46) first (Routine.seq_runs (pin 46)
    (Routine.seq_runs (pin 46) init_ move) end_)
  have eq : (classified c epoch ev).db.links=
      (setHomes (names c.tag epoch.bounds) (Sentinels.Symbolic.RecordKeys.Event.named c.tag ev) epoch.db.links ls).ret.data := by
    rw [classified,←splitHomes_named];rfl
  have result : LinksChange c.registry c.extra s.heap t.heap (classified c epoch ev).db.links := by
    rw [eq]
    change LinksChange _ _ _ z.heap _
    rw [heap];exact net
  have n : entries.length=ls.length := by simpa only [List.length_map,Registry.Native.Lane.get,ls] using congrArg List.length snap.order
  have su : u.size=s.size+ls.length := snap.size
  have sx : x.size=u.size := congrArg (fun h => h.keys.card) same
  have sy : y.size=x.size := congrArg Finset.card change_.keys
  have unitEq : BucketMemory.Native.Historical.unit N=unit N := rfl
  refine ⟨t,tr.mono ?_ ?_,result.transition old.index.joint old.index.aligned,
    (returned_in f y z 20).trans (back.trans (ep''.trans (ep'.trans ep))),
    BucketMemory.Native.Historical.archive_eq result.same⟩
  · change 14+17*ls.length+1+(6+1+(BucketMemory.Native.Historical.unit N*ls.length+1)+1+
      (6+4*entries.length))≤homesCost N _
    rw [unitEq,n,len,homesCost,Nat.add_mul];omega
  · change max (s.size+ls.length) (max (max u.size x.size) y.size)≤_
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Split
