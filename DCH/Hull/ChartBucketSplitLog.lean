module

public import DCH.Hull.ChartBucketLeafInsert
public import DCH.Parametric.NavigationOverflow
import Mathlib.Tactic

/-! Record an overflow as soon as the two pages are published. The
separator is made from their historical high and low keys, so the caller
never supplies a geometric separator. The parent field is deliberately
left blank until the parent is known. In particular a root overflow can
be logged before the new root has been allocated. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native.Historical (SideAt Preserves)
open Merger.Physical.BridgeCode (Script Atom ops)
open Registry.Native (Mem fresh fresh_free addKey)
open LeafPage (emit emit_runs)
open Batch (Cell)
open scoped Classical

def Raw (page : ℕ→ℕ) (tag : Point→ℕ) (d : Rows 6) (fb : Row) : Word → Word → List Event → Prop
  | w,_,[] => w=.nil
  | w,parent,e::xs => ∃i v a,w=.ptr i ∧ d.lookup i=some v ∧
      v 0=.ptr (page e.old) ∧ v 1=.ptr (page e.sibling) ∧ parent=.ptr (page e.parent) ∧
      v 3=.ptr a ∧ SideAt fb tag d a (.separator (Key.named tag e.leftHigh) (Key.named tag e.rightLow)) ∧
      Raw page tag d fb (v 2) (v 0) xs

variable {h k d : Rows 6} {fb : Row} {tag : Point→ℕ} {page : ℕ→ℕ} {x y : Key} {a b : ℕ}
variable {w parent : Word} {xs : List Event}

theorem Raw.mono (old : Raw page tag h fb w parent xs) (keep : Preserves h k) :
    Raw page tag k fb w parent xs := by
  induction xs generalizing w parent with
  | nil => exact old
  | cons ev xs ih =>
    obtain ⟨i,v,sep,ptr,rd,left,right,root,edge,cut,tail⟩ := old
    exact ⟨i,v,sep,ptr,keep _ _ rd,left,right,root,edge,cut.mono keep,ih tail⟩

theorem Raw.remap {next : ℕ→ℕ} (old : Raw page tag h fb w parent xs)
    (eq : ∀e∈xs,∀j∈[e.old,e.sibling,e.parent],next j=page j) :
    Raw next tag h fb w parent xs := by
  induction xs generalizing w parent with
  | nil => exact old
  | cons ev xs ih =>
    obtain ⟨i,v,sep,ptr,rd,left,right,root,edge,cut,tail⟩ := old
    have fixed := eq ev List.mem_cons_self
    refine ⟨i,v,sep,ptr,rd,?_,?_,?_,edge,cut,ih tail (fun e he => eq e (.tail _ he))⟩
    · rw [fixed _ (by simp)];exact left
    · rw [fixed _ (by simp)];exact right
    · rw [fixed _ (by simp)];exact root

def Region (h d : Rows 6) (fb : Row) (tag : Point→ℕ) (r : ℕ) (j : Fin 4) (x : Key) :=
  ∃p s a,HierarchySeekMachine.Held (Arena.project h) r 1 (.ptr p) ∧
    HierarchySeekMachine.Held (Arena.project h) p 3 (.ptr s) ∧
    HierarchySeekMachine.Held (Arena.project h) s j (.ptr a) ∧ SideAt fb tag d a (.key x)

abbrev Path (h : Rows 6) := Region h h

theorem paths {α : Type} {child slot : α→ℕ} {r d a v n ord nav st w}
    (published : NavigationPublishSplit.Published child slot fb tag h r d a v n ord nav st w) :
    Path h fb tag r 3 st.dir.high ∧ Path h fb tag r 2 st.dir.low := by
  obtain ⟨_,l,_,_,_,_,bounds,_⟩ := published.directory
  obtain ⟨p,s,b,one,two,lo,hi,lk,hk,vl,vh⟩ := bounds.get
  exact ⟨⟨p,s,b,one,two,hi,hk,vh⟩,⟨p,s,l,one,two,lo,lk,vl⟩⟩

def read : Registry.Native.Code := ops [
  .read 0 1 4,.read 4 3 4,.read 4 3 4,.read 4 1 4,
  .read 1 1 5,.read 5 3 5,.read 5 2 5,.read 5 1 5,
  .assignment (.constant 1 6)]

def loaded (s : Mem) (i j : ℕ) :=
  ((s.put 4 (.ptr i)).put 5 (.ptr j)).put 6 (.scalar 1)

theorem field {i : ℕ} {j : Fin 4} {v : Word}
    (p : HierarchySeekMachine.Held (Arena.project h) i j v) :
    ∃row,h.lookup i=some row ∧ row (Fin.castAdd 2 j)=v := by
  obtain ⟨z,rd,hit⟩ := p
  obtain ⟨row,read,rfl⟩ := LeafPage.Numeric.physical rd
  exact ⟨_,read,hit⟩

theorem read_exec (s : Mem) (keep : Preserves d s.heap)
    (left : Region s.heap d fb tag a 3 x) (right : Region s.heap d fb tag b 2 y)
    (l : s.reg 0=.ptr a) (r : s.reg 1=.ptr b) :
    ∃i j,read.exec s=some (loaded s i j) ∧ PageKeyMachine.KeyAt (Arena.project d) fb i x ∧
      PageKeyMachine.KeyAt (Arena.project d) fb j y ∧
      (∀z∈x.origin,z.Valid tag) ∧ ∀z∈y.origin,z.Valid tag := by
  obtain ⟨p,z,g,f,o,u,⟨i,_,_,rd,hit,_⟩,valid⟩ := left
  obtain ⟨q,w,k,f',o',u',⟨j,_,_,rd',hit',_⟩,valid'⟩ := right
  obtain ⟨_,h₁,a₁⟩ := field f
  obtain ⟨_,h₂,a₂⟩ := field o
  obtain ⟨_,h₃,a₃⟩ := field u
  have up := NavigationSpliceRepack.projected keep
  obtain ⟨_,h₄,a₄⟩ := field (v:=.ptr i) (j:=1) ⟨_,up _ _ rd,rfl⟩
  obtain ⟨_,h₅,a₅⟩ := field f'
  obtain ⟨_,h₆,a₆⟩ := field o'
  obtain ⟨_,h₇,a₇⟩ := field u'
  obtain ⟨_,h₈,a₈⟩ := field (v:=.ptr j) (j:=1) ⟨_,up _ _ rd',rfl⟩
  refine ⟨i,j,?_,hit,hit',valid,valid'⟩
  simp only [show Fin.castAdd 2 (1:Fin 4)=(1:Fin 6) from rfl,
    show Fin.castAdd 2 (2:Fin 4)=(2:Fin 6) from rfl,
    show Fin.castAdd 2 (3:Fin 4)=(3:Fin 6) from rfl] at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  simp [read,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,loaded,l,r,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,
    a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈]

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
