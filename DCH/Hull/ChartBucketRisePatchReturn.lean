module

public import DCH.Hull.ChartBucketRisePatchExact
import Mathlib.Tactic

/-! A continuation for the return walk. Each pending ancestor accepts the changed child at its old navigation address, after arbitrary writes inside that child’s local area. -/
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


def Resume (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base h : Rows 4)
    (l : Page α) (n : ℕ) (A : Finset ℕ) (ptr : Word) (Q : Mem→Prop) :=
  ∀s : Mem,∀p : Ports,p.node=n → Effect h s.heap A → Foot addr (Pin addr slot fb tag base) s.heap l p A →
    Input s p.low p.high ptr → s.reg 23=flagWord ptr → ∃t duration peak,loop.Runs s t duration peak ∧ Q t

theorem Effect.enlarge (eff : Effect h k A) (sub : A⊆B) : Effect h k B :=
  ⟨eff.shape,fun i hi => eff.frame i (fun hit => hi (sub hit))⟩

theorem Effect.preserve (eff : Effect h k A) (pass : Kept base h) (off : Disjoint base.keys A) :
    Kept base k := fun i r rd =>
  (eff.frame i (Finset.disjoint_left.mp off (Finmap.mem_of_lookup_eq_some rd))).trans (pass i r rd)

theorem Resume.step (upper : Resume addr slot fb tag base h (.link l r) n (branchArea n d x y ∪ (A∪B)) tail Q)
    (off : Disjoint (branchArea n d x y) (A∪B)) (apart_ : Disjoint A B)
    (base_ : Kept base s.heap)
    (lower_ : Effect h s.heap (A∪B))
    (lhs : Foot addr (Pin addr slot fb tag base) s.heap l L A)
    (rhs : Foot addr (Pin addr slot fb tag base) s.heap r R B)
    (focus_ : Focus s.heap left_ (.ptr a) tail n d x y L.node R.node L.low R.high L.high R.low)
    (input : Input s (child left_ L.low R.low) (child left_ L.high R.high) (.ptr a))
    (marked : s.reg 23=flagWord (.ptr a)) :
    ∃t duration peak,loop.Runs s t duration peak ∧ Q t := by
  have go : test.target s=some true := by simp [test,Comparison.target,input.nil_,marked,flagWord]
  obtain ⟨t,dt,pt,call,eq,new_⟩ := resolve_exact s focus_ (lhs.binding base_) (rhs.binding base_) input
  have change_ : Changed s.heap t.heap d x y := eq ▸ change focus_.site
  have result_ : Foot addr (Pin addr slot fb tag base) t.heap (.link l r) (L.pair R n d y)
      (branchArea n d x y ∪ (A∪B)) := eq ▸ lhs.result rhs focus_.site off apart_
  let u := t.put 23 (flagWord tail)
  have eff : Effect h u.heap (branchArea n d x y ∪ (A∪B)) := by
    rw [Finset.union_comm]
    exact lower_.next change_.effect
  obtain ⟨v,_,_,run,done⟩ := upper u _ rfl eff result_ new_.next rfl
  have start := Routine.seq_runs 0 call (flag.sound 0 (flag_exec new_)).1
  exact ⟨v,_,_,Routine.while_step go start run,done⟩

theorem Resume.left (upper : Resume addr slot fb tag base h (.link l r) n (branchArea n d x y ∪ (A∪B)) tail Q)
    (off : Disjoint (branchArea n d x y) (A∪B)) (apart_ : Disjoint A B)
    (base_ : Kept base h) (away : Disjoint base.keys A)
    (rhs : Foot addr (Pin addr slot fb tag base) h r R B)
    (site : Site h n d x y i R.node) (cut : h.lookup x=some (sepRow b R.low))
    (frame_ : h.lookup a=some (cell true n R.high tail)) (absent : a∉A) :
    Resume addr slot fb tag base h l i A (.ptr a) Q := by
  intro s L eq eff lhs input marked
  subst i
  have blocked := (Finset.disjoint_union_right.mp off).1
  have same := fun i hi => eff.frame i (Finset.disjoint_left.mp blocked hi)
  have focus_ : Focus s.heap true (.ptr a) tail n d x y L.node R.node L.low R.high L.high R.low :=
    ⟨⟨_,rfl,(eff.frame _ absent).trans frame_⟩,site.move same,_,_,(same _ (by simp [branchArea,touch])).trans cut,rfl⟩
  exact upper.step off apart_ (eff.preserve base_ away) (eff.enlarge Finset.subset_union_left)
    lhs (rhs.stay eff apart_.symm) focus_ input marked

theorem Resume.right (upper : Resume addr slot fb tag base h (.link l r) n (branchArea n d x y ∪ (A∪B)) tail Q)
    (off : Disjoint (branchArea n d x y) (A∪B)) (apart_ : Disjoint A B)
    (base_ : Kept base h) (away : Disjoint base.keys B)
    (lhs : Foot addr (Pin addr slot fb tag base) h l L A)
    (site : Site h n d x y L.node j) (cut : h.lookup x=some (sepRow L.high b))
    (frame_ : h.lookup a=some (cell false n L.low tail)) (absent : a∉B) :
    Resume addr slot fb tag base h r j B (.ptr a) Q := by
  intro s R eq eff rhs input marked
  subst j
  have blocked := (Finset.disjoint_union_right.mp off).2
  have same := fun i hi => eff.frame i (Finset.disjoint_left.mp blocked hi)
  have focus_ : Focus s.heap false (.ptr a) tail n d x y L.node R.node L.low R.high L.high R.low :=
    ⟨⟨_,rfl,(eff.frame _ absent).trans frame_⟩,site.move same,_,_,(same _ (by simp [branchArea,touch])).trans cut,rfl⟩
  exact upper.step off apart_ (eff.preserve base_ away) (eff.enlarge Finset.subset_union_right)
    (lhs.stay eff apart_) rhs focus_ input marked

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
