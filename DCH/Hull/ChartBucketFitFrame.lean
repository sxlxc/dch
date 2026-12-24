module

public import DCH.Hull.ChartBucketFitRepair
import Mathlib.Tactic

/-! Save the selected parent and its increased arity in two upper
registers. The sweep reclaims the entire path before registration and
keeps the three arguments of the terminal allocator intact. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}
open Merger.Physical.BridgeCode (Script Atom ops)
variable {N M : ℕ}
local notation "ρ" => NavigationRoute.port
variable {src dst out : Full}

open Registry.Native (fresh fresh_free)

def recover : Script (PageKeyMachine.Width+47) 6 := ops [
  .read (ρ 28) 0 (ρ 45),.read (ρ 28) 1 (ρ 40),.assignment (.constant 1 (ρ 41)),
  .assignment (.arithmetic .add (ρ 40) (ρ 41) (ρ 40))]
def finish : FullProg := .seq (ρ 46) (recover.code (ρ 46)) clearFull
def descend : FullProg := .seq (ρ 46) search finish
def steps (N M : ℕ) (c : Config) (x : Leaf) (z : Parent) :=
  searchTime N M c x 1 z+4*count c x 1 z+13

theorem recover_runs (done : Decided c fb 0 z x i src dst) (zero : dst.reg (ρ 46)=.scalar 0) :
    ∃out,(recover.code (ρ 46)).Runs dst out 8 dst.size ∧
      RegisterMap.gather ports out=RegisterMap.gather ports dst ∧ LocalInput c x z i (small out) := by
  have found := arrive done
  obtain ⟨tail,eq,focus⟩ := deepest c x 0 z []
  have stack := found.stack
  unfold frames at stack
  rw [eq] at stack
  generalize ptr : dst.reg (ρ 28)=arg at stack
  cases stack with
  | @cons j _ _ _ _ data _ _ =>
    obtain ⟨row,rd,values⟩ := LeafPage.Numeric.physical data
    have page : row 0=.ptr (c.page z.1) := congrFun values 0
    have value : row 1=.scalar (z.2.arity:ℝ) := congrFun values 1
    let a := (dst.put (ρ 45) (.ptr (c.page z.1))).put (ρ 40) (.scalar (z.2.arity:ℝ))
    let out := (a.put (ρ 41) (.scalar 1)).put (ρ 40) (.scalar ((z.2.arity:ℝ)+1))
    have exec : recover.exec dst=some out := by
      simp [recover,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,ptr,rd,page,value,a,out]
    have same : RegisterMap.gather ports out=RegisterMap.gather ports dst := by
      refine congrArg₂ PointerMachine.Store.mk ?_ rfl
      funext i
      have ne (j : Fin 47) (high : 36≤j) : ports i≠ρ j := by
        intro eq
        have val := congrArg Fin.val eq
        change i.val=PageKeyMachine.Width+j.val at val
        have lt : i.val<PageKeyMachine.Width+32+4 := i.isLt
        omega
      change out.reg (ports i)=dst.reg (ports i)
      simp [out,a,Store.put,ne 40 (by decide),ne 41 (by decide),ne 45 (by decide)]
    have pass (i : Fin 32) : out.reg (ports (pin i))=dst.reg (ports (pin i)) :=
      congrArg (fun s => s.reg (pin i)) same
    refine ⟨out,(recover.sound _ exec).1.mono (by decide) le_rfl,same,(pass 22).trans found.key,
      (pass 20).trans found.page,(pass 2).trans found.compare,?_,?_,?_⟩
    · change out.reg (ρ 46)=_
      simp [out,a,Store.put,zero]
    · change out.reg (ρ 45)=_
      simp [out,a,Store.put]
    · change out.reg (ρ 40)=_
      simp [out,Store.put]

theorem flush (done : Decided c fb 0 z x i src dst)
    (same : RegisterMap.gather ports out=RegisterMap.gather ports dst)
    (input : LocalInput c x z i (small out)) :
    ∃v,clearFull.Runs out v (4*count c x 1 z+3) out.size ∧ v.heap=src.heap ∧ LocalInput c x z i (small v) := by
  obtain ⟨u,path,heap,reg,head,zero⟩ := done.trace
  obtain ⟨a,_,ids,initial,found⟩ := path.path
  let v := RegisterMap.gather ports dst
  have active : Arena.Managed (F:=4) v.heap ids := heap.symm ▸ found.managed
  obtain ⟨b,first,rows,_,_,kept⟩ := active.sweep (s:=v) (head.trans found.head) (zero.trans found.null)
  have before : b.heap=a.heap := by rw [rows,show v.heap=u.heap from heap,outside _ _ ids found.kept found.rows]
  have arg : b.reg (pin 23)=.ptr (fresh src.heap) :=
    (kept (PageKeyMachine.port 23)).trans ((reg 23 (by decide)).trans (found.saved.trans initial.save))
  have live : fresh src.heap∈b.heap := by rw [before,initial.heap];simp [RegisterMap.gather]
  have second := Arena.freePtr_runs b _ arg live
  have len : ids.length=count c x 1 z := found.count
  rw [len] at first
  let result : Seek.Mem := ⟨b.reg,b.heap.erase (fresh src.heap)⟩
  have run : clear.Runs v result (4*count c x 1 z+3) v.size :=
    (Routine.seq_runs null_ first second).mono (by omega) (max_le le_rfl first.output_size)
  have eq : result.heap=src.heap := by
    change b.heap.erase (fresh src.heap)=src.heap
    rw [before,initial.heap]
    change (src.heap.insert (fresh src.heap) _).erase _=_
    apply Finmap.ext_lookup
    intro i
    by_cases hit : i=fresh src.heap
    · subst i;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr (fresh_free src.heap)]
    · rw [Finmap.lookup_erase_ne hit,Finmap.lookup_insert_of_ne _ hit]
  have saved : v=RegisterMap.gather ports out := same.symm
  rw [saved] at run
  have full := RegisterMap.runs clear ports out.reg run
  rw [RegisterMap.store_gather] at full
  let final_ := RegisterMap.store ports out.reg result
  have pass (i : Fin 32) : final_.reg (ports (pin i))=out.reg (ports (pin i)) := by
    change RegisterMap.words ports _ _ _=_
    rw [RegisterMap.inside]
    exact (kept (PageKeyMachine.port i)).trans (congrArg (fun s => s.reg (pin i)) saved)
  have high (j : Fin 47) (hj : 36≤j) : final_.reg (ρ j)=out.reg (ρ j) := by
    apply RegisterMap.outside
    intro i eq
    have val := congrArg Fin.val eq
    change i.val=PageKeyMachine.Width+j.val at val
    have lt : i.val<PageKeyMachine.Width+32+4 := i.isLt
    omega
  exact ⟨final_,full,eq,(pass 22).trans input.query,(pass 20).trans input.page,(pass 2).trans input.sign,
    (high 46 (by decide)).trans input.zero,(high 45 (by decide)).trans input.head,(high 40 (by decide)).trans input.arity⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
