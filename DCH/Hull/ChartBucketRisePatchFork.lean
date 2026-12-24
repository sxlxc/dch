module

public import DCH.Hull.ChartBucketRisePatchView
import Mathlib.Tactic

/-! The bounded pointer routine for one ancestor fork. It recomputes the
midpoint from the two physical children and overwrites the existing
route and separator without growing the heap. -/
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
    {l r : Page α} {h k : Rows 4} {i j d n hd left right a b x y z u v w : ℕ}


variable {p q lo hi lv rv : ℕ} {s t : Mem}

def refresh : Routine 32 4 :=
  .seq 0 ((PageEditMachine.compute.code 0).bank 16) (put.code 0)

theorem refresh_stable : RecordFields.Stable refresh :=
  ((RecordFields.script_stable _ _).bank 16).seq (RecordFields.script_stable _ _) _

theorem Site.mono (old : Site h n d x y i j) (keep : Kept h k) : Site k n d x y i j := by
  obtain ⟨nav,⟨_,_,de⟩,⟨_,_,cu⟩,⟨_,nu⟩,dist,sep⟩ := old
  exact ⟨keep _ _ nav,⟨_,_,keep _ _ de⟩,⟨_,_,keep _ _ cu⟩,⟨_,keep _ _ nu⟩,dist,sep⟩

theorem insert_kept (keep : Kept h k) {v : Fin 4→Word} : Kept (h.insert i v) (k.insert i v) := by
  intro j row rd
  by_cases eq : j=i
  · subst j;rw [Finmap.lookup_insert] at rd ⊢;exact rd
  rw [Finmap.lookup_insert_of_ne _ eq] at rd ⊢;exact keep _ _ rd

theorem result_kept (keep : Kept h k) :
    Kept (result h l r d x y lo hi lv rv p q) (result k l r d x y lo hi lv rv p q) :=
  insert_kept (insert_kept (insert_kept keep))

structure Changed (h k : Rows 4) (d x y : ℕ) : Prop where
  shape : k.keys=h.keys
  frame : ∀z,z≠d → z≠x → z≠y → k.lookup z=h.lookup z

theorem change (old : Site h n d x y i j) :
    Changed h (result h l r d x y lo hi lv rv p q) d x y := by
  constructor
  · obtain ⟨_,_,a₁⟩ := old.desc
    obtain ⟨_,_,a₂⟩ := old.cut
    obtain ⟨_,a₃⟩ := old.numeric
    have m₁ := Finmap.mem_of_lookup_eq_some a₁
    have m₂ := Finmap.mem_of_lookup_eq_some a₂
    have m₃ := Finmap.mem_of_lookup_eq_some a₃
    ext t
    simp only [result,Finmap.mem_keys,Finmap.mem_insert]
    grind
  · intro z n₁ n₂ n₃
    unfold result
    rw [Finmap.lookup_insert_of_ne _ n₂,Finmap.lookup_insert_of_ne _ n₁,Finmap.lookup_insert_of_ne _ n₃]

theorem refresh_on (s : Mem) (kept : Kept h s.heap) (old : Site h n d x y i j)
    (data : Operands addr slot fb tag (outside h d x y) l r i j a b p q)
    (lp : s.reg 0=.ptr a) (rp : s.reg 1=.ptr b)
    (start : s.reg 16=.ptr n) (lower : s.reg 17=.ptr p) (upper : s.reg 18=.ptr q) :
    ∃t,refresh.Runs s t 100 s.size ∧ (∃k,Published addr slot fb tag l r h k n d x y i j p q ∧ Kept k t.heap) ∧
      Changed s.heap t.heap d x y ∧
      ∀m : Fin 32,16 ≤ m.val → t.reg m=s.reg m := by
  have before : Kept (outside h d x y) s.heap := fun _ _ rd => kept _ _ (prior _ _ rd)
  obtain ⟨_,lhs⟩ := data.left
  obtain ⟨_,rhs⟩ := data.right
  obtain ⟨lo,inner,lv,lhead,llo,lhi,ls⟩ := lhs.get.2.read
  obtain ⟨other,hi,rv,rhead,rlo,rhi,rs⟩ := rhs.get.2.read
  obtain ⟨m,exec,heap,lo_,hi_,lv_,rv_,num,den⟩ :=
    compute_exec (s.base (K:=16)) lo hi lv rv inner other (endpoint l.high) (endpoint r.low)
      lp rp (before _ _ lhead) (before _ _ rhead) (before _ _ lhi) (before _ _ rlo)
  let u := m.extend (s.extra (R:=16) (K:=16))
  have same : u.heap=s.heap := heap
  have moved : Site u.heap n d x y i j := same.symm ▸ old.mono kept
  have high (j : Fin 32) (big : 16 ≤ j.val) : u.reg j=s.reg j := by
    have eq : Fin.natAdd 16 (⟨j.val-16,by omega⟩ : Fin 16)=j := Fin.ext (by simp;omega)
    rw [←eq]
    simp only [u,Store.extend,Fin.addCases_right,Store.extra]
  obtain ⟨t,update,res,pass⟩ := put_exec u moved l r ((high 16 (by decide)).trans start)
    ((high 17 (by decide)).trans lower) ((high 18 (by decide)).trans upper)
    lo_ hi_ lv_ rv_ num den
  have first := (PageEditMachine.compute.code 0).bank_runs (s.extra (R:=16) (K:=16))
    (PageEditMachine.compute.sound 0 exec).1
  rw [Store.extend_base] at first
  have size : u.size=s.size := congrArg (fun h => h.keys.card) same
  refine ⟨t,(Routine.seq_runs 0 first (put.sound 0 update).1).mono (by decide)
    (max_le le_rfl size.le),?_,?_,fun j hj => (pass j hj).trans (high j hj)⟩
  · rw [res,same]
    exact ⟨_,certify old data llo rhi ls rs,result_kept kept⟩
  · rw [res,same]
    exact change (old.mono kept)


theorem refresh_runs (s : Mem) (old : Site s.heap n d x y i j)
    (data : Operands addr slot fb tag (outside s.heap d x y) l r i j a b p q)
    (lp : s.reg 0=.ptr a) (rp : s.reg 1=.ptr b)
    (start : s.reg 16=.ptr n) (lower : s.reg 17=.ptr p) (upper : s.reg 18=.ptr q) :
    ∃t,refresh.Runs s t 100 s.size ∧ Published addr slot fb tag l r s.heap t.heap n d x y i j p q ∧
      ∀m : Fin 32,16 ≤ m.val → t.reg m=s.reg m := by
  obtain ⟨t,call,⟨k,out,keep⟩,changed_,pass⟩ := refresh_on s (fun _ _ rd => rd) old data lp rp start lower upper
  have eq : k=t.heap := by
    apply Finmap.ext_lookup
    intro z
    cases rd : k.lookup z with
    | none =>
      have off := Finmap.lookup_eq_none.mp rd
      rw [←Finmap.mem_keys,out.shape,←changed_.shape,Finmap.mem_keys] at off
      exact (Finmap.lookup_eq_none.mpr off).symm
    | some v => exact (keep _ _ rd).symm
  subst k
  exact ⟨t,call,out,pass⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
