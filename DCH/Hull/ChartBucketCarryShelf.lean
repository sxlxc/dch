module

public import DCH.Hull.ChartBucketCarryTip
import Mathlib.Tactic

/-! A suspended higher-level store. Its own rows and the siblings
off the search path are private to the current stack frame. Its
selected child's rows are owned by the recursive call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

abbrev Tier := Sentinels.Symbolic.Tree
abbrev Focus := Page.Focus ℕ

def namedStore (c : Config) (page : ℕ→ℕ) (k) (z : Tier (k+1)) :=
  Sentinels.Symbolic.RecordKeys.Store.named c.tag (location page k) z.2
def namedFocus (c : Config) (page : ℕ→ℕ) (x : Leaf) (k) (z : Tier (k+1)) : Focus :=
  Page.Focus.named c.tag (location page k) (focus c x k z)

def held (a : Layout) (r : ℕ) (h : Rows 6) :=
  available (externalHeap h a.children) r a.descriptor a.header a.ordinary a.history

theorem held_eq (a : Layout) (r) (h : Rows 6) :
    Arena.project (F:=4) (a.kept r h)=held a r h := by
  unfold Layout.kept held
  rw [NavigationSpliceRepack.projectedCore]
  rfl

theorem kept_together {a : Layout} {r} {h f u : Rows 6} (sep : Anchor.Together h f u)
    (live : ∀j∈a.mask r,j∈f.keys) :
    Kept (Arena.project h) (held a r u) ∧ Kept (held a r f) (held a r u) := by
  rw [←held_eq,←held_eq]
  refine ⟨NavigationSpliceRepack.projected ?_,NavigationSpliceRepack.projected (a.mono r sep.callerRow)⟩
  intro j row hit
  have free : j∉a.mask r := fun mem => sep.separate _ (Finmap.mem_of_lookup_eq_some hit) (live _ mem)
  rw [a.outside r u free]
  have eq := sep.localRow _ _ hit
  rw [Anchor.row_refl] at eq
  exact eq

structure Shelf (c : Config) (fb : Row) (f : Rows 6) (r d : ℕ) (n : ℕ) (p : Focus)
    (a : Layout) (left : List Cell) (at_ : Cell) (right : List Cell) : Prop where
  resident : ∃v level,NavigationRepack.Resident (externalHeap f a.children) r a.descriptor a.header v level
    a.ordinary a.history
  spine : Spine f a.children
  head : ∃row,f.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children
  cut : a.children=left++at_::right
  descriptor : d=at_.descriptor
  distinct : ∀j∈left,j.descriptor≠d
  arity : a.children.length=n
  bounded : a.ordinary.length≤1+12*n ∧ a.history.length≤4+6*(3*n+1)
  live : ∀j∈a.mask r,j∈f.keys
  before : List.Forall₂ (Tip fb c.tag (held a r f)) (left.map Cell.descriptor) (prior p.path)
  after : List.Forall₂ (Tip fb c.tag (held a r f)) (right.map Cell.descriptor) (following p.path)

variable {c : Config} {fb : Row} {f h u : Rows 6} {r d n e : ℕ} {p : Focus} {a : Layout}
    {left right : List Cell} {at_ : Cell} {l b : Element}

theorem Shelf.mono (old : Shelf c fb f r d n p a left at_ right) (keep : Preserves f u) :
    Shelf c fb u r d n p a left at_ right := by
  obtain ⟨v,level,res⟩ := old.resident
  obtain ⟨row,rd,hd⟩ := old.head
  have alive (j) (mem : j∈a.mask r) : j∈u.keys := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (old.live j mem)
    exact Finmap.mem_of_lookup_eq_some (keep _ _ rd)
  have projected : Kept (held a r f) (held a r u) := by
    rw [←held_eq,←held_eq];exact NavigationSpliceRepack.projected (a.mono r keep)
  exact ⟨⟨v,level,NavigationSpliceRepack.lift res (NavigationSpliceRepack.hide keep _)⟩,
    Split.Log.spine old.spine keep,⟨row,keep _ _ rd,hd⟩,old.cut,old.descriptor,old.distinct,old.arity,
    old.bounded,alive,old.before.imp (fun _ _ t => t.mono projected),
    old.after.imp (fun _ _ t => t.mono projected)⟩

def stream (left right : List Cell) (d e : ℕ) := left.map Cell.descriptor++d::e::right.map Cell.descriptor

theorem append_tips {R : α→β→Prop} {xs us ys vs} (x : List.Forall₂ R xs us) (y : List.Forall₂ R ys vs) :
    List.Forall₂ R (xs++ys) (us++vs) := by
  induction x with
  | nil => exact y
  | cons h _ ih => exact .cons h ih

theorem tip_mem {R : α→β→Prop} {xs ys} (x : List.Forall₂ R xs ys) {b} (mem : b∈ys) :
    ∃a,R a b := by
  induction x with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨_,h⟩
    · exact ih hit

theorem Shelf.connect (old : Shelf c fb f r d n p a left at_ right)
    (sep : Anchor.Together h f u) (one : Tip fb c.tag (Arena.project h) d l)
    (two : Tip fb c.tag (Arena.project h) e b) :
    let seq := NavigationOverflow.sequence p l b
    Shelf c fb u r d n p a left at_ right ∧
    Ref id (held a r u) (.tip l) d ∧ Ref id (held a r u) (.tip b) e ∧
    List.Forall₂ (fun i z => Ref id (held a r u) (.tip z) i) (stream left right d e) seq ∧
    (∀z∈seq,Bounds id (slot (held a r u)) fb c.tag (held a r u) z) ∧ seq.length=n+1 ∧
    left.length≤n := by
  have live := old.mono sep.callerRow
  have same := (kept_together sep old.live).1
  have first := one.mono same
  have second := two.mono same
  have rel : List.Forall₂ (Tip fb c.tag (held a r u)) (stream left right d e)
      (NavigationOverflow.sequence p l b) :=
    append_tips live.before (.cons first (.cons second live.after))
  have size := live.arity
  rw [live.cut,List.length_append,List.length_cons] at size
  refine ⟨live,first.1,second.1,rel.imp (fun _ _ t => t.1),?_,?_,by omega⟩
  · intro z mem
    obtain ⟨_,t⟩ := tip_mem rel mem
    exact t.2
  · have eq := rel.length_eq
    simp only [stream,List.length_append,List.length_cons,List.length_map] at eq
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
