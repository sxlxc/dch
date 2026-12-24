module

public import DCH.Hull.ChartSlotArchiveLog
import Mathlib.Tactic

/-! Allocate one log entry and link it to the private arena's release list. -/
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

abbrev Ledger := Store 38 6
abbrev RecordCode := Routine 38 6
abbrev ledger (s : Machine) (a : Word) : Ledger := s.extend (fun _ : Fin 1 => a)

def line (p : Point) (prev release : Word) : Slot.Row :=
  ![.scalar p.1,.scalar p.2,prev,.nil,.nil,release]

theorem releaseLine (before : Release m w) (free : i∉m) (p : Point) (prev : Word) :
    Release (m.insert i (line p prev w)) (.ptr i) := by
  obtain ⟨all_,spine,nd,cover,first⟩ := before
  have miss : i∉all_ := fun mem => free (show i∈m.keys from cover ▸ List.mem_toFinset.mpr mem)
  refine ⟨i::all_,⟨⟨_,Finmap.lookup_insert _,first⟩,?_⟩,List.nodup_cons.mpr ⟨miss,nd⟩,?_,rfl⟩
  · clear cover first nd
    induction all_ with
    | nil => trivial
    | cons a all_ ih =>
      obtain ⟨⟨row,rd,link⟩,rest⟩ := spine
      have ne : a≠i := fun eq => miss (eq ▸ List.mem_cons_self)
      exact ⟨⟨_,(Finmap.lookup_insert_of_ne _ ne).trans rd,link⟩,
        ih rest (fun mem => miss (.tail _ mem))⟩
  · rw [List.toFinset_cons,cover]
    ext; simp [Finmap.mem_keys]

def loadXY : Fragment := ops [.read 0 0 1,.read 1 0 2,.read 1 1 1]
def loadedXY (s : Machine) (p : Point) :=
  (s.put 2 (.scalar p.1)).put 1 (.scalar p.2)

theorem Scanning.loadXY_runs
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) :
    (loadXY.code 0).Runs s (loadedXY s x.point) 6 s.size := by
  have hit : x∈(A++P)++(x::X++B) := by simp
  obtain ⟨_,v,found,px,py⟩ := Merger.Physical.SourceSplice.Chain.hasPayload st.family.current.thread.cells hit
  obtain ⟨b,rd,fields⟩ := (st.ok.packed_.at_ _ _ found).low
  obtain ⟨r,cur,base,_⟩ := st.nextCell
  have at_ : s.reg 0=.ptr x.addr := st.pos
  have point : r 0=.ptr x.base := base.trans
    (congrArg Word.ptr (st.family.current.hull.handles x hit).symm)
  have ev : loadXY.exec s=some (loadedXY s x.point) := by
    have hx : b 0=.scalar x.point.1 := (fields 0).trans px
    have hy : b 1=.scalar x.point.2 := (fields 1).trans py
    simp [loadXY,loadedXY,ops,Script.exec,Atom.exec,at_,cur,point,st.ok.lookup rd,hx,hy,Store.put]
    funext j;fin_cases j <;> rfl
  exact (loadXY.sound 0 ev).1

def recordText : Script 38 6 := ops [.write 3 0 2,.write 3 1 1,.write 3 2 37,.write 3 5 25,
  .assignment (.copy 3 25),.assignment (.copy 3 37)]
def recordCode : RecordCode :=
  .seq 0 (Arena.blankPtr (R:=34) (F:=4) 3) (recordText.code 0)

def recorded (s : Machine) (p : Point) (w : Word) (i : ℕ) : Machine :=
  ⟨((s.put 3 (.ptr i)).put 25 (.ptr i)).reg,s.heap.insert i (line p w (s.reg 25))⟩

set_option maxRecDepth 4096 in
theorem recordCode_runs (s : Machine) (w : Word) (p : Point)
    (a : s.reg 2=.scalar p.1) (b : s.reg 1=.scalar p.2) :
    ∃i,i∉s.heap ∧ recordCode.Runs (ledger s w) (ledger (recorded s p w i) (.ptr i)) 14 (s.size+1) := by
  let i := s.heap.keys.sup Nat.succ
  let t : Ledger := ⟨Function.update (ledger s w).reg 3 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  have off : i∉s.heap.keys := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h)
  have row : Function.update (Function.update (Function.update (Function.update
      (fun _ : Fin 6 => Word.nil) 0 (.scalar p.1)) 1 (.scalar p.2)) 2 w)
      5 (s.reg 25)=line p w (s.reg 25) := by
    funext f;fin_cases f <;> rfl
  have ev : recordText.exec t=some (ledger (recorded s p w i) (.ptr i)) := by
    have x : (ledger s w).reg 2=.scalar p.1 := a
    have y : (ledger s w).reg 1=.scalar p.2 := b
    have head_ : (ledger s w).reg 37=w := rfl
    have prior : (ledger s w).reg 25=s.reg 25 := rfl
    simp [recordText,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,x,y,head_,prior,row]
    rw [ledger,Store.extend,PointerMachine.Store.mk.injEq]
    exact ⟨by funext j;fin_cases j <;> rfl,rfl⟩
  have first : (Arena.blankPtr (R:=34) (F:=4) 3).Runs (ledger s w) t 1 (s.size+1) :=
    Arena.blankPtr_runs (R:=34) (F:=4) (ledger s w) 3
  exact ⟨i,fun h => off (Finmap.mem_keys.mpr h),
    (Routine.seq_runs 0 first (recordText.sound 0 ev).1).mono
      (by decide) (max_le le_rfl first.output_size)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
