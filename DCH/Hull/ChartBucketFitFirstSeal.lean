module

public import DCH.Hull.ChartBucketFitFramed
import Mathlib.Tactic

/-! The first parent descriptor points to a newly allocated terminal.
This remains true in a caller heap that contains dangling addresses. -/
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}


namespace Shield
open NavigationResidentCreate (allocation)
open Arena
open Merger.Physical.BridgeCode (Script Atom ops)

private theorem allocation_data (s : PairPage.Mem) (j : Fin 47) :
    let a := s.heap.keys.sup Nat.succ
    let t := allocation s j
    t.heap.lookup a=some (fun _=>.nil) ∧ a∉s.heap.keys ∧ t.heap.keys=Insert.insert a s.heap.keys ∧ t.size=s.size+1 ∧
    (∀ i,i≠a → t.heap.lookup i=s.heap.lookup i) := by
  let a := s.heap.keys.sup Nat.succ
  have fresh : a∉s.heap.keys := fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)
  have keys : (allocation s j).heap.keys=Insert.insert a s.heap.keys := by ext i;simp [allocation,a,Finmap.mem_keys]
  exact ⟨Finmap.lookup_insert _,fresh,keys,by change (allocation s j).heap.keys.card=_;rw [keys,Finset.card_insert_of_notMem fresh];rfl,
    fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩


theorem terminal {time peak}
    (run : NavigationResidentCreate.program.Runs s t time peak)
    (head : s.reg 17=w) (descEq : t.reg 46=.ptr d) :
    ∀k,marker t.heap d=some (.ptr k) → k∉s.heap.keys := by
  let r := s.heap.keys.sup Nat.succ
  let s₁ := allocation s 45
  let d := s₁.heap.keys.sup Nat.succ
  let s₂ := allocation s₁ 46
  let term := s₂.heap.keys.sup Nat.succ
  let s₃ := allocation s₂ 43
  obtain ⟨r₁,freeR,k₁,z₁,reg₁⟩ := allocation_data s 45
  obtain ⟨d₂,freeD,k₂,z₂,reg₂⟩ := allocation_data s₁ 46
  obtain ⟨term₃,freeT,k₃,z₃,reg₃⟩ := allocation_data s₂ 43
  change s₁.heap.lookup r=some (fun _=>Word.nil) at r₁
  change s₂.heap.lookup d=some (fun _=>Word.nil) at d₂
  change s₃.heap.lookup term=some (fun _=>Word.nil) at term₃
  change r∉s.heap.keys at freeR
  change d∉s₁.heap.keys at freeD
  change term∉s₂.heap.keys at freeT
  change s₁.heap.keys=Insert.insert r s.heap.keys at k₁
  change s₂.heap.keys=Insert.insert d s₁.heap.keys at k₂
  change s₃.heap.keys=Insert.insert term s₂.heap.keys at k₃
  change s₁.size=s.size+1 at z₁
  change s₂.size=s₁.size+1 at z₂
  change s₃.size=s₂.size+1 at z₃
  have rd : r≠d := fun eq => freeD (eq ▸ Finmap.mem_of_lookup_eq_some r₁)
  have r₂ : s₂.heap.lookup r=some (fun _=>.nil) := (reg₂ _ rd).trans r₁
  have rt : r≠term := fun eq => freeT (eq ▸ Finmap.mem_of_lookup_eq_some r₂)
  have dt : d≠term := fun eq => freeT (eq ▸ Finmap.mem_of_lookup_eq_some d₂)
  have r₃ : s₃.heap.lookup r=some (fun _=>.nil) := (reg₃ _ rt).trans r₂
  have d₃ : s₃.heap.lookup d=some (fun _=>.nil) := (reg₃ _ dt).trans d₂
  let blank : Fin 6→Word := fun _=>.nil
  let page := Function.update blank 3 (.ptr d)
  let desc := Function.update (Function.update blank 2 (.ptr term)) 4 w
  let terminal := Function.update blank 2 (.ptr r)
  let h := ((s₃.heap.insert r page).insert d desc).insert term terminal
  let b : PairPage.Mem := ⟨Function.update s₃.reg 0 (.ptr r),h⟩
  have init : NavigationResidentCreate.prepare.exec s₃=some b := by
    simp [NavigationResidentCreate.prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,show s₃.reg 45=.ptr r from rfl,
      show s₃.reg 46=.ptr d from rfl,show s₃.reg 43=.ptr term from rfl,show s₃.reg 17=w from head,
      r₃,d₃,term₃,Finmap.lookup_insert_of_ne _ rd.symm,Finmap.lookup_insert_of_ne _ rt.symm,
      Finmap.lookup_insert_of_ne _ dt.symm,h,b,page,terminal,desc,blank]
  have pr : h.lookup r=some page := (Finmap.lookup_insert_of_ne _ rt).trans ((Finmap.lookup_insert_of_ne _ rd).trans (Finmap.lookup_insert _))
  have dr : h.lookup d=some desc := (Finmap.lookup_insert_of_ne _ dt).trans (Finmap.lookup_insert _)

  obtain ⟨m,a,baseCall,rep,_,addr,published,free,frame,header,keys,space,untouched⟩ :=
    Parametric.SecondaryHeader.create_full_runs (b.base (R:=39) (K:=8)) (show (b.base (K:=8)).reg 0=.ptr r from rfl) pr
  let t := m.extend (b.extra (R:=39) (K:=8))
  have call := Parametric.SecondaryHeader.create.bank_runs (b.extra (R:=39) (K:=8)) baseCall
  rw [Store.extend_base] at call
  have da : d≠a := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some dr)

  have saved : t.heap.lookup d=some desc := (frame d rd.symm da).trans dr
  have all_ := Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s 45)
    (Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s₁ 46) (Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s₂ 43)
      (Routine.seq_runs 0 (NavigationResidentCreate.prepare.sound 0 init).1 call)))

  have runEq := PairPage.identical run all_
  rw [runEq] at descEq ⊢
  have same : t.reg 46=.ptr d := rfl
  have address := Word.ptr.inj (descEq.symm.trans same)
  intro k hit
  rw [address,marker,saved,Option.map_some] at hit
  have eq : term=k := Word.ptr.inj (Option.some.inj hit)
  rw [←eq]
  intro mem
  apply freeT
  rw [k₂,k₁]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem)

end Shield

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
