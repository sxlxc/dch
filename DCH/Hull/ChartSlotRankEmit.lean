module

public import DCH.Hull.ChartSlotPackedLeaf
public import DCH.Hull.ChartSlotState
import Mathlib.Tactic

/-! Run one rank step and write all three payload words from the private register bank. -/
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

open RecordFields (Growing script_effect)
open Merger.Physical.BridgeCode (Script Atom ops)

theorem growing_blank {R : ℕ} (i : Fin (R+4)) : Growing (Arena.blankPtr (R:=R) (F:=4) i) := by
  intro pc;simp only [Arena.blankPtr];split <;> trivial

theorem growing_step : Growing Blocks.step := by
  have take_ : Growing Slot.take :=
    ((growing_blank (R:=5) 5).seq (script_effect true _ _) 7).branch (script_effect true _ _) _
  have alloc_ : Growing Slot.allocate := (script_effect true _ _).seq take_ _
  have batch_ : Growing Slot.Batch.program :=
    (script_effect true _ _).seq ((script_effect true _ _).loop _ _) _
  have slots : Growing Slot.Gate.runSlots :=
    (script_effect true _ _).seq ((batch_.seq alloc_ 7).map Slot.Gate.route) _
  have prepare : Growing Slot.Gate.program := (growing_locate.bank 3).seq slots _
  have ensure : Growing Blocks.ensure :=
    ((growing_blank (R:=8) 7).seq (script_effect true _ _) 9).branch (script_effect true _ _) _
  have push : Growing Blocks.push := (script_effect true _ _).seq (script_effect true _ _) _
  have publish : Growing Blocks.publish := push.seq ((script_effect true _ _).loop _ _) _
  have install : Growing Blocks.install := ensure.seq publish _
  have all_ : Growing Blocks.schedule := prepare.seq (install.bank 3) _
  exact (script_effect true _ _).seq ((all_.bank 1).seq (script_effect true _ _) 0) 0

abbrev Transaction := PointerMachine.Store (16+8) 6
def offer (x : Fin 24 → Word) : Slot.Payload := ⟨x 16,x 17,x 18⟩
def commit : Script (16+8) 6 := ops [.write 8 2 16,.write 8 3 17,.write 8 4 18]
def issue : Routine (16+8) 6 := .seq 0 (Blocks.step.bank 8) (commit.code 0)
def schedule : Code 24 := RecordFields.routine issue 3

theorem growing_issue : Growing issue :=
  (growing_step.bank 8).seq (script_effect true commit 0) 0

theorem growing_schedule : Growing schedule := widen_growing growing_issue 3

variable {v b : Tagged hs hp j} {e : Slot.Table (epochHeight j)}
  {r : Route (epochHeight j)} {z k : Rows 6} {s : Transaction}

theorem state_heap {s t : Blocks.Work} (ok : Blocks.State v db ids s m) (eq : t.reg=s.reg) :
    Blocks.State v db ids t m := by
  cases s;cases t;cases eq
  exact ⟨⟨ok.ready.root,ok.ready.level,ok.ready.pool,ok.ready.rank,
    ok.ready.separated,ok.ready.release⟩,ok.space⟩

theorem commit_runs (s : Transaction) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ok : Blocks.State v db ids s.base m) (known : db.Known r) (ptr : s.reg 8=.ptr (db.addr r)) :
    ∃k,(commit.code 0).Runs s ⟨s.reg,k ∪ frame⟩ 6 s.size ∧ k.Disjoint frame ∧
      Blocks.State v db ids (PointerMachine.Store.base (K:=8) (⟨s.reg,k ∪ frame⟩ : Transaction)) k ∧
      Slot.Stored v db ids m k (s.reg 12) (s.reg 13) r (offer s.reg) := by
  obtain ⟨row,rd,_⟩ := ok.ready.pool.table.read r known
  have hit : s.heap.lookup (db.addr r)=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let k := m.insert (db.addr r) ((offer s.reg).write row)
  have stamp : Function.update (Function.update (Function.update row 2 (s.reg 16)) 3
      (s.reg 17)) 4 (s.reg 18)=(offer s.reg).write row := by
    funext f;fin_cases f <;> rfl
  have ev : commit.exec s=some ⟨s.reg,k ∪ frame⟩ := by
    simp [commit,ops,Script.exec,Atom.exec,ptr,hit,stamp,k,←Finmap.insert_union,←eq]
  have patch : Blocks.Rewrite m k [db.addr r] := Blocks.Rewrite.patch rd rfl
  have stable := Slot.Payload.stable ok.ready.pool.table ok.ready.separated known rd (offer s.reg)
  have after : Blocks.State v db ids (PointerMachine.Store.base (K:=8) (⟨s.reg,k ∪ frame⟩ : Transaction)) k :=
    ok.payloads (frame:=frame) stable patch.keys.symm (patch.keep ok.ready.release)
  exact ⟨k,(commit.sound 0 ev).1,patch.away dis,after,after.ready.schedule,
    ⟨_,Finmap.lookup_insert _,rfl⟩,patch,stable⟩

theorem commit_holds (ok : Blocks.State v db ids s.base m) (old : Blocks.Payloads db ids m z)
    (more : db.Extends e) (known : e.Known r) {free count : Word} {val : Slot.Payload}
    (data_ : Slot.Stored b e js z k free count r val) :
    content k e r=val ∧ ∀u,db.Known u → u≠r → content k e u=content m db u := by
  obtain ⟨row,rd,eq⟩ := data_.saved
  refine ⟨by simp [Group.content,rd,eq],?_⟩
  intro u live ne
  obtain ⟨p,hp,_⟩ := ok.ready.pool.table.read u live
  obtain ⟨q,hq,same⟩ := old.2 _ (Finmap.mem_of_lookup_eq_some hp)
    (fun yes => ok.ready.separated _ yes u live rfl) _ hp
  have apart := (data_.schedule.pool.table.inj (more.known live) known).mt ne
  have found := data_.effect.outside _ (mt List.mem_singleton.mp apart)
  rw [more.held _ live,hq] at found
  unfold Group.content;rw [more.held _ live,found,hp]
  exact congrArg (fun f : Fin 3 → Word => Payload.mk (f 0) (f 1) (f 2))
    (show ![q 2,q 3,q 4]=![p 2,p 3,p 4] by rw [same 2 (by decide),same 3 (by decide),same 4 (by decide)])

structure Committed (a b : Tagged hs hp j) (db e : Slot.Table (epochHeight j))
    (js : List ℕ) (m k : Rows 6) (r : Route (epochHeight j))
    (x y : Fin 24 → Word) : Prop where
  state : Blocks.State b e js ⟨y ∘ Fin.castAdd 8,k⟩ k
  extends_ : db.Extends e
  known : e.Known r
  pointer : y 8=.ptr (e.addr r)
  carried : (plan (degree j) a.data.frame.epoch.head.ranks).retired++
    a.data.frame.epoch.head.free=r::b.data.frame.epoch.head.free
  ranks : b.data.frame.epoch.head.ranks=(plan (degree j) a.data.frame.epoch.head.ranks).finish r
  roots : content k e r=offer x
  kept : ∀u,db.Known u → u≠r → content k e u=content m db u
  saved : ∀i : Fin 8,y (Fin.natAdd 16 i)=x (Fin.natAdd 16 i)

/-- A write through the selected slot cannot disturb an unrelated
non-slot row. The first two fields always survive and a nonnumeric
second field rules out even a payload edit. -/
def IdleRows (db : Table h) (ids : List ℕ) (m k : Rows 6) :=
  ∀i row,m.lookup i=some row → i∉ids → (∀u,db.Known u → i≠db.addr u) →
    ∃v,k.lookup i=some v ∧ v 0=row 0 ∧ v 1=row 1 ∧
      ((∀x,row 1≠.scalar x) → v=row)

theorem idle_rows (old : Blocks.Payloads db ids m z)
    (known : e.Known r) {free count : Word} {val : Slot.Payload}
    (data_ : Slot.Stored b e js z k free count r val) : IdleRows db ids m k := by
  intro i row rd miss outside
  have orig := (old.1 _ (Finmap.mem_of_lookup_eq_some rd) miss outside).trans rd
  by_cases eq : i=e.addr r
  · subst i
    obtain ⟨v,hit,x,y⟩ := data_.stable.slots _ known _ orig
    obtain ⟨u,read_,number⟩ := data_.schedule.pool.table.read _ known
    rw [hit] at read_;cases Option.some.inj read_
    exact ⟨v,hit,x,y,fun h => (h _ (y.symm.trans number)).elim⟩
  · exact ⟨row,(data_.effect.outside _ (mt List.mem_singleton.mp eq)).trans orig,
      rfl,rfl,fun _ => rfl⟩

theorem issue_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Transaction) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ok : Blocks.State v db ids s.base m) :
    let b := (v.add p big room fresh_).ret
    ∃t k e js r,issue.Runs s t (215*(j+1)+7) (s.size+2) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ IdleRows db ids m k ∧ Committed v b db e js m k r s.reg t.reg := by
  obtain ⟨t,z,js,e,r,run,heap,away,state,held,more,known,ptr,pick,ranks⟩ :=
    Blocks.step_runs v p big room fresh_ s.base eq dis ok
  let u := t.extend s.extra
  have bank := Blocks.step.bank_runs s.extra run
  rw [Store.extend_base] at bank
  have state_ : Blocks.State (v.add p big room fresh_).ret e js u.base z := by
    dsimp only [u];rw [Store.base_extend];exact state
  obtain ⟨k,last,dis_,next,data_⟩ := commit_runs u heap away state_ known ptr
  have save (i : Fin 8) : u.reg (Fin.natAdd 16 i)=s.reg (Fin.natAdd 16 i) := by
    simp only [u,Store.extend,Fin.addCases_right];rfl
  have roots : offer u.reg=offer s.reg := by
    rfl
  obtain ⟨post,keep⟩ := commit_holds ok held more known data_
  have all_ := Routine.seq_runs 0 bank last
  exact ⟨_,k,e,js,r,all_.mono (by omega) (max_le le_rfl bank.output_size),rfl,dis_,idle_rows held known data_,
    state_heap next rfl,more,known,ptr,pick,ranks,post.trans roots,keep,save⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
