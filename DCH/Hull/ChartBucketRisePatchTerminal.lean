module

public import DCH.Hull.ChartBucketRisePatchLoop
import Mathlib.Tactic

/-! When a child retains its address, the historical slot can still move.
Read the two replacement bounds from the live child, redirect the parent's
terminal, and seed the unwinding loop with its actual extreme keys. -/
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


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)

variable {root : ℕ} {fs : List (Page.Frame α)} {f : Page.Frame α}
open HierarchySeekMachine (flagWord)
open Merger.Physical.BridgeCode (set)

variable {e : Item α}

def seed : Code := ops [.read 28 3 6,.read 28 1 7,.read 7 3 8,.read 8 2 9,.read 8 3 10,
  .read 9 1 19,.read 10 1 20,.write 27 1 6,.write 27 3 9]

def terminal (d p l : ℕ) := PageSeekMachine.nodeRow .nil d (.ptr p) (.ptr l)

structure Terminal (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 4)
    (n : ℕ) (A : Finset ℕ) (e : Item α) : Prop where
  old : ∃d l,h.lookup n=some (terminal d (addr e.data) l)
  off : n∉A
  child_ : NavigationBuildMachine.Bounds addr slot fb tag (mask h (Insert.insert n A)) e

theorem seed_exec (s : Mem) (edge : Terminal addr slot fb tag s.heap n A e)
    (page : s.reg 28=.ptr (addr e.data)) (node : s.reg 27=.ptr n) :
    ∃t lo hi,seed.exec s=some t ∧ Effect s.heap t.heap {n} ∧
      Ready addr slot fb tag (mask t.heap A) (.tip e) n lo hi ∧
      t.reg 19=.ptr lo ∧ t.reg 20=.ptr hi ∧ ∀j : Fin 32,21 ≤ j.val → t.reg j=s.reg j := by
  let base := mask s.heap (Insert.insert n A)
  have low : Kept base s.heap := trim
  have edge_ := edge.child_
  obtain ⟨pg,d,read,ds,ref⟩ := edge_.indexed e List.mem_cons_self
  obtain ⟨hd,side,u,⟨pg',pg_,header⟩,⟨hdr,rdh,at_⟩,
    ⟨side_,rs,sl⟩,⟨side',rs',su⟩,lower,upper,vl,vr⟩ := edge_.get
  obtain rfl := Option.some.inj (read.symm.trans pg_)
  obtain rfl := Option.some.inj (rs.symm.trans rs')
  have lowCut := lower
  obtain ⟨lo,_,aux,readL,lk,_⟩ := lower
  obtain ⟨hi,_,aux',readR,hk,_⟩ := upper
  obtain ⟨oldD,oldL,old⟩ := edge.old
  let next := terminal d (addr e.data) (slot e.data)
  let regs := ((((((s.put 6 (.ptr d)).put 7 (.ptr hd)).put 8 (.ptr side)).put 9 (.ptr (slot e.data))).put 10
    (.ptr u)).put 19 (.ptr lo)).put 20 (.ptr hi)
  let t : Mem := ⟨regs.reg,s.heap.insert n next⟩
  have hit : t.heap.lookup n=some next := Finmap.lookup_insert _
  have other (j) (hj : j≠n) : t.heap.lookup j=s.heap.lookup j := Finmap.lookup_insert_of_ne _ hj
  have keep : Kept base (mask t.heap A) := by
    intro j row rd
    rw [show base=mask s.heap (Insert.insert n A) from rfl,mask_lookup] at rd
    split at rd
    · contradiction
    rename_i outside
    simp only [Finset.mem_insert,not_or] at outside
    rw [mask_lookup,ite_eq_right outside.2,other j outside.1];exact rd
  have patch : Function.update (Function.update (terminal oldD (addr e.data) oldL) 1 (.ptr d)) 3
      (.ptr (slot e.data))=next := by funext k;fin_cases k <;> rfl
  have alive := Finmap.mem_of_lookup_eq_some old
  have shape : t.heap.keys=s.heap.keys := by
    ext i
    simp only [t,Finmap.mem_keys,Finmap.mem_insert]
    grind
  have nav : PageSeekMachine.Stored addr slot fb tag (mask t.heap A) (.tip e) n d .nil :=
    .tip (by rw [mask_lookup,ite_eq_right edge.off];exact hit) (lowCut.mono keep) vl (ref.mono keep)
  refine ⟨t,lo,hi,?_,⟨shape,fun _ no => other _ (by simpa using no)⟩,
    ⟨⟨d,.nil,nav⟩,keep_key lk keep,keep_key hk keep,vl,vr⟩,rfl,rfl,?_⟩
  · have read_ := low _ _ read
    have rdh_ := low _ _ rdh
    have rs_ := low _ _ rs
    have rl_ := low _ _ readL
    have rr_ := low _ _ readR
    simp [seed,ops,Script.exec,Atom.exec,page,node,read_,rdh_,rs_,rl_,rr_,header,at_,sl,su,
      ds,Store.put,BTree.Addressed.DirectoryMachine.row,old,t,regs,Finmap.insert_insert,patch]
  · intro j big
    simp [t,regs,Store.put,show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,
      show j≠9 by omega,show j≠10 by omega,show j≠19 by omega,show j≠20 by omega]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
