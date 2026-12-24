module

public import DCH.Hull.ChartBucketRisePatchReturn
import Mathlib.Tactic

/-! Derive the new child interface directly from the reads and two writes at a terminal, and continue the original unwind loop. -/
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

variable {s t : Mem} {left_ : Bool} {ptr tail : Word} {C : Finset ℕ}
  {old : Item α} {fs : List (Page.Frame α)} {Q : Mem → Prop}
open PairPage (identical)
open HierarchySeekMachine (flagWord)



theorem Resume.seed_runs {oldD oldL : ℕ}
    (upper_ : Resume addr slot fb tag base s.heap (.tip e) n {n} ptr Q)
    (low : Kept base s.heap) (fresh : Bounds addr slot fb tag base e)
    (old : s.heap.lookup n=some (terminal oldD (addr e.data) oldL))
    (page : s.reg 28=.ptr (addr e.data)) (node : s.reg 27=.ptr n)
    (cursor : s.reg 21=ptr) (nil_ : s.reg 22=.nil) :
    ∃t duration peak,close.Runs s t duration peak ∧ Q t := by
  obtain ⟨pg,d,read,ds,ref⟩ := fresh.indexed e List.mem_cons_self
  obtain ⟨hd,side,u,⟨pg',pg_,header⟩,⟨hdr,rdh,at_⟩,
    ⟨side_,rs,sl⟩,⟨side',rs',su⟩,lower,upper,vl,vr⟩ := fresh.get
  obtain rfl := Option.some.inj (read.symm.trans pg_)
  obtain rfl := Option.some.inj (rs.symm.trans rs')
  have lowCut := lower
  obtain ⟨lo,_,aux,readL,lk,_⟩ := lower
  obtain ⟨hi,_,aux',readR,hk,_⟩ := upper
  let next := terminal d (addr e.data) (slot e.data)
  let regs := ((((((s.put 6 (.ptr d)).put 7 (.ptr hd)).put 8 (.ptr side)).put 9 (.ptr (slot e.data))).put 10
    (.ptr u)).put 19 (.ptr lo)).put 20 (.ptr hi)
  let t : Mem := ⟨regs.reg,s.heap.insert n next⟩
  have hit : t.heap.lookup n=some next := Finmap.lookup_insert _
  have other (j) (hj : j≠n) : t.heap.lookup j=s.heap.lookup j := Finmap.lookup_insert_of_ne _ hj
  have patch : Function.update (Function.update (terminal oldD (addr e.data) oldL) 1 (.ptr d)) 3
      (.ptr (slot e.data))=next := by funext k;fin_cases k <;> rfl
  have alive := Finmap.mem_of_lookup_eq_some old
  have shape : t.heap.keys=s.heap.keys := by
    ext i
    simp only [t,Finmap.mem_keys,Finmap.mem_insert]
    grind
  have step : seed.exec s=some t := by
    have read_ := low _ _ read
    have rdh_ := low _ _ rdh
    have rs_ := low _ _ rs
    have rl_ := low _ _ readL
    have rr_ := low _ _ readR
    simp [seed,ops,Script.exec,Atom.exec,page,node,read_,rdh_,rs_,rl_,rr_,header,at_,sl,su,
      ds,Store.put,BTree.Addressed.DirectoryMachine.row,old,t,regs,Finmap.insert_insert,patch]
  obtain ⟨first,last,root,dd,fl,lr,dir⟩ := ref.read
  let p : Ports := ⟨n,d,lo,hi,first,last,root⟩
  have supply : Supply addr slot fb tag base e p (slot e.data) := ⟨rfl,dd,fl,lr,dir,lk,hk,lowCut,vl,vr⟩
  have pin : Pin addr slot fb tag base e p (slot e.data) :=
    ⟨supply,⟨_,read,ds⟩,hd,side,u,⟨_,read,header⟩,⟨_,rdh,at_⟩,⟨_,rs,sl⟩,⟨_,rs,su⟩,⟨_,readL,rfl⟩,⟨_,readR,rfl⟩⟩
  have effect : Effect s.heap t.heap {n} := ⟨shape,fun _ no => other _ (by simpa using no)⟩
  have inp : Input t lo hi ptr := ⟨rfl,rfl,cursor,nil_⟩
  let v := t.put 23 (flagWord ptr)
  obtain ⟨z,_,_,call,done⟩ := upper_ v p rfl effect (.tip hit pin) inp.next rfl
  exact ⟨z,_,_,Routine.seq_runs 0 (seed.sound 0 step).1 (Routine.seq_runs 0 (flag.sound 0 (flag_exec inp)).1 call),done⟩

theorem Site.children {d' x' y' i' j'}
    (one : Site h n d x y i j) (two : Site h n d' x' y' i' j') : i=i' ∧ j=j' := by
  have same := Option.some.inj (one.nav.symm.trans two.nav)
  exact ⟨Word.ptr.inj (congrFun same 2),Word.ptr.inj (congrFun same 3)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
