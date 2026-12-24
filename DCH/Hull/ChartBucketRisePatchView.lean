module

public import DCH.Hull.ChartBucketRisePatchWrite
import Mathlib.Tactic

/-! The two operand subtrees may share keys or historical tips. Exclude
only the three writable rows from their support, and reestablish the
ordinary and historical search views together. -/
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

def outside (h : Rows 4) (d x y : ℕ) := Arena.clearedRows h [d,x,y]

theorem prior : Kept (outside h d x y) h := by
  intro j row rd
  rw [outside,Arena.clearedRows_lookup] at rd
  split at rd <;> first | exact rd | contradiction

theorem keep_key {v : Key} (key : KeyAt h fb p v) (keep : Kept h k) : KeyAt k fb p v := by
  obtain ⟨l,r,read,⟨a,al,av⟩,⟨b,bl,bv⟩⟩ := key
  exact ⟨l,r,keep _ _ read,⟨a,keep _ _ al,av⟩,⟨b,keep _ _ bl,bv⟩⟩

structure Operands (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 4)
    (l r : Page α) (i j a b p q : ℕ) : Prop where
  left : ∃key,PageSeekMachine.Stored addr slot fb tag h l i a key
  right : ∃key,PageSeekMachine.Stored addr slot fb tag h r j b key
  high : KeyAt h fb p l.high
  low : KeyAt h fb q r.low
  valid : (∀z∈l.high.origin,z.Valid tag) ∧ ∀z∈r.low.origin,z.Valid tag

theorem Operands.mono (data : Operands addr slot fb tag h l r i j a b p q) (keep : Kept h k) :
    Operands addr slot fb tag k l r i j a b p q := by
  obtain ⟨⟨u,left⟩,⟨v,right⟩,high,low,valid⟩ := data
  exact ⟨⟨u,left.mono keep⟩,⟨v,right.mono keep⟩,keep_key high keep,keep_key low keep,valid⟩

structure Published (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (l r : Page α)
    (h k : Rows 4) (n d x y i j p q : ℕ) : Prop where
  site : Site k n d x y i j
  sep : k.lookup x=some (sepRow p q)
  stored : PageSeekMachine.Stored addr slot fb tag k (Page.link l r) n d (.ptr x)
  directory : BTree.Addressed.DirectoryMachine.Stored (fun c => addr c.data) k
    (QueryPageMachine.directory (Page.link l r)) y
  shape : k.keys=h.keys
  frame : ∀z,z≠d → z≠x → z≠y → k.lookup z=h.lookup z

theorem certify (old : Site h n d x y i j)
    (data : Operands addr slot fb tag (outside h d x y) l r i j a b p q)
    (left_ : (outside h d x y).lookup lo=some (keyRow (endpoint l.low)))
    (right_ : (outside h d x y).lookup hi=some (keyRow (endpoint r.high)))
    (lhs : BTree.Addressed.DirectoryMachine.Stored (fun c => addr c.data) (outside h d x y)
      (QueryPageMachine.directory l) lv)
    (rhs : BTree.Addressed.DirectoryMachine.Stored (fun c => addr c.data) (outside h d x y)
      (QueryPageMachine.directory r) rv) :
    Published addr slot fb tag l r h (result h l r d x y lo hi lv rv p q) n d x y i j p q := by
  let k := result h l r d x y lo hi lv rv p q
  obtain ⟨dx,dy,xy⟩ := old.distinct
  have frame (z) (n₁ : z≠d) (n₂ : z≠x) (n₃ : z≠y) : k.lookup z=h.lookup z := by
    unfold k result
    rw [Finmap.lookup_insert_of_ne _ n₂,Finmap.lookup_insert_of_ne _ n₁,
      Finmap.lookup_insert_of_ne _ n₃]
  have keep : Kept (outside h d x y) k := by
    intro z row rd
    rw [outside,Arena.clearedRows_lookup] at rd
    split at rd
    · contradiction
    rename_i fresh
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
    rw [frame _ fresh.1 fresh.2.1 fresh.2.2];exact rd
  obtain ⟨⟨u,left⟩,⟨v,right⟩,high,low,vl,vr⟩ := data.mono keep
  have cut : k.lookup x=some (sepRow p q) := Finmap.lookup_insert _
  have descriptor : k.lookup d=some (descRow lo hi y) :=
    (Finmap.lookup_insert_of_ne _ dx).trans (Finmap.lookup_insert _)
  have root : k.lookup y=some (route l r lv rv) := by
    unfold k result
    rw [Finmap.lookup_insert_of_ne _ xy.symm,Finmap.lookup_insert_of_ne _ dy.symm,Finmap.lookup_insert]
  have nav := (frame _ old.separate.1 old.separate.2.1 old.separate.2.2).trans old.nav
  have dir : BTree.Addressed.DirectoryMachine.Stored (fun c => addr c.data) k
      (QueryPageMachine.directory (Page.link l r)) y :=
    .fork (separator l.high r.low) (QueryPageMachine.separator_value l.high r.low) root
      (lhs.mono keep) (rhs.mono keep)
  have reference : Ref addr k (Page.link l r) d :=
    ⟨lo,hi,y,descriptor,keep _ _ left_,keep _ _ right_,dir⟩
  have here : CutAt k fb x (.separator l.high r.low) := by
    refine ⟨p,q,.nil,?_,high,low⟩
    have cast : ((Physical.Entry.cutTag (.separator l.high r.low)).val:ℝ)=1 := by norm_num [Physical.Entry.cutTag]
    rw [cast];exact cut
  have valid : ∀z∈(Cut.separator l.high r.low).origin,z.Valid tag :=
    fun z hz => (List.mem_append.mp hz).elim (vl z) (vr z)
  refine ⟨⟨nav,⟨_,_,descriptor⟩,⟨_,_,cut⟩,⟨_,root⟩,old.distinct,old.separate⟩,cut,
    .fork here valid nav reference left right,dir,?_,frame⟩
  obtain ⟨_,_,a₁⟩ := old.desc
  obtain ⟨_,_,a₂⟩ := old.cut
  obtain ⟨_,a₃⟩ := old.numeric
  have m₁ := Finmap.mem_of_lookup_eq_some a₁
  have m₂ := Finmap.mem_of_lookup_eq_some a₂
  have m₃ := Finmap.mem_of_lookup_eq_some a₃
  ext t
  simp only [result,Finmap.mem_keys,Finmap.mem_insert]
  grind

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
