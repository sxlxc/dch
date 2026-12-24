module

public import DCH.Hull.ChartBucketRisePatchExecute
import Mathlib.Tactic

/-! Identify the exact routes and descriptor addresses in the numeric link call by matching the two allocations to its actual execution. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}


open PageEditMachine (compute forkFields descFields)
open QueryPageMachine (insert_fresh)
open PairPage (identical)
open MakeRecord (made make_runs)

theorem unused (h : Rows 4) : QueryPageMachine.fresh h ∉ h.keys :=
  fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)

theorem link_data (s : PageEditMachine.Mem)
    (left : Binding addr slot fb tag s.heap l L) (right : Binding addr slot fb tag s.heap r R)
    (lp : s.reg 0=.ptr L.descriptor) (rp : s.reg 1=.ptr R.descriptor)
    {t time peak} (run : PageEditMachine.link.Runs s t time peak)
    (out : t.reg 0=.ptr d) (ref : Ref addr t.heap (.link l r) d) :
    ∃ y,d∉s.heap.keys ∧ y∉s.heap.keys ∧ d≠y ∧
      t.heap.lookup d=some (descRow L.first R.last y) ∧
      t.heap.lookup y=some (route l r L.root R.root) := by
  obtain ⟨v,prep,base_,lo,hi,lv,rv,num,den⟩ := compute_exec s _ _ _ _ _ _ _ _ lp rp left.desc right.desc
    left.upper right.lower
  let fork := made v 14 forkFields
  let u := made fork 0 descFields
  let y := QueryPageMachine.fresh v.heap
  let i := QueryPageMachine.fresh fork.heap
  have fw : v.reg ∘ forkFields=route l r L.root R.root := by
    funext j
    fin_cases j
    · exact num
    · exact den
    · exact lv
    · exact rv
  have read_ : fork.heap.lookup y=some (route l r L.root R.root) := by
    change (v.heap.insert y (v.reg ∘ forkFields)).lookup y=_
    rw [fw];exact Finmap.lookup_insert _
  have go := Routine.seq_runs 0 (compute.sound 0 prep).1
    (Routine.seq_runs 0 (make_runs v 14 forkFields (by decide)) (make_runs fork 0 descFields (by decide)))
  have eq : t=u := identical run go
  rw [eq] at out ref ⊢
  change Word.ptr i=.ptr d at out
  have id_ := Word.ptr.inj out
  subst d
  have fresh : i∉fork.heap.keys := unused _
  have ne : i≠y := fun hit => fresh (hit.symm ▸ Finmap.mem_of_lookup_eq_some read_)
  have before : Kept v.heap fork.heap := (insert_fresh ..).1
  have after : Kept fork.heap u.heap := (insert_fresh ..).1
  refine ⟨y,?_,?_,ne,?_,after _ _ read_⟩
  · rw [←base_];exact fun mem => fresh (PageSeekMachine.kept_keys before mem)
  · rw [←base_];exact unused _
  obtain ⟨a,b,c,hd_,_⟩ := ref.read
  have raw_ : u.heap.lookup i=some (fork.reg ∘ descFields) := Finmap.lookup_insert _
  have same := Option.some.inj (raw_.symm.trans hd_)
  have first : L.first=a := Word.ptr.inj (lo.symm.trans (congrFun same 0))
  have last : R.last=b := Word.ptr.inj (hi.symm.trans (congrFun same 1))
  have ptr : y=c := Word.ptr.inj (congrFun same 2)
  rw [first,last,ptr];exact hd_

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
