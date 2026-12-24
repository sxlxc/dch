module

public import DCH.Hull.ChartSlotArchiveLogPush
import Mathlib.Tactic

/-! Record a pending deletion while preserving the successor cursor and both arena frames. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {bs : List Bill}

variable {ps : List Point}

theorem Scanning.after_mark
    (st : Scanning hs ranks d node frame L A P X B l s H m mate)
    (same : Same s t) (ready : Descent.Ready t H mate m frame) :
    Scanning hs ranks d node frame L A P X B l t H m mate ∧ Safe s t := by
  refine ⟨⟨st.family,st.joined,ready,st.closed,st.flags,st.seen,?_,
    (same.2 0 (.inl rfl)).trans st.pos,
    (same.2 35 (.inr (by decide))).trans st.first,
    (same.2 34 (.inr (by decide))).trans st.last,
    (same.2 4 (.inr (by decide))).trans st.root,
    (same.2 8 (.inr (by decide))).trans st.zero⟩,?_⟩
  · have old := st.guarded_
    simp only [Guard,test,Comparison.target] at old ⊢
    rw [same.2 0 (.inl rfl),same.2 34 (.inr (by decide)),same.2 6 (.inr (by decide)),
      same.2 7 (.inr (by decide))]
    exact old
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact same.2 _ (.inr (by decide))

def note : RecordCode := .seq 0 ((loadXY.code 0).bank 1) recordCode

set_option maxRecDepth 4096 in
theorem Scanning.note_runs
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate)
    (old : ProtectedLog H m mate w ps) :
    ∃t k a,note.Runs (ledger s w) (ledger t a) 21 (s.size+1) ∧
      Safe s t ∧ Kept H m mate H k mate ∧ ProtectedLog H k mate a (x.point::ps) ∧
      Scanning hs ranks d node frame L A P (x::X) B l t H k mate := by
  obtain ⟨i,free,run⟩ := recordCode_runs (loadedXY s x.point) w x.point rfl rfl
  change i∉s.heap at free
  rw [st.ok.heap,Finmap.mem_union,not_or] at free
  have total := Routine.seq_runs 0 ((loadXY.code 0).bank_runs (fun _ : Fin 1 => w) st.loadXY_runs) run
  let k := m.insert i (line x.point w (s.reg 25))
  let t := recorded (loadedXY s x.point) x.point w i
  have more (a : ℕ) (ha : a∈m) : k.lookup a=m.lookup a :=
    Finmap.lookup_insert_of_ne _ (fun eq => free.1 (eq ▸ ha))
  have kept : Kept H m mate H k mate := by
    exact ⟨fun a r hr => ⟨r,(more a (Finmap.mem_of_lookup_eq_some hr)).trans hr,rfl⟩,
      fun a ha away => ⟨more _ ha,away⟩⟩
  have ready : Descent.Ready t H mate k frame := by
    refine ⟨?_,?_,st.ok.packed_.move more,releaseLine st.ok.release free.1 x.point w⟩
    · change s.heap.insert i _=m.insert i _ ∪ frame
      rw [st.ok.heap,Finmap.insert_union];rfl
    intro a ha live
    exact (Finmap.mem_insert.mp ha).elim (fun eq => free.2 (eq ▸ live)) (fun h => st.ok.dis a h live)
  refine ⟨t,k,.ptr i,total.mono le_rfl (max_le (Nat.le_succ _) le_rfl),?_,kept,
    ⟨_,_,rfl,Finmap.lookup_insert _,st.ok.packed_.outside free.1,rfl,rfl,old.kept kept⟩,
    st.family,st.joined,ready,st.closed,st.flags.keep kept (Finset.Subset.refl _),st.seen,
    st.guarded_,st.pos,st.first,st.last,st.root,st.zero⟩
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rfl

def choose : Comparison 38 := .equal 2 1
def running : Comparison 38 := .equal 6 7
def recordedBody : RecordCode := .seq 0 ((mark.code 0).bank 1)
  (.branch choose ((advance.code 0).bank 1) (.seq 0 note (body.bank 1)))
def recordedLoop : RecordCode := .repeatWhile running 0 recordedBody

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
