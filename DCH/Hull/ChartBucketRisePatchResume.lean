module

public import DCH.Hull.ChartBucketRisePatchLeafReturn
import Mathlib.Tactic

/-! Match the in-place return walk against the actual stack produced by retracing the recorded binary search. Reassembly discharges the layout postcondition one ancestor at a time. -/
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


variable {marks : List Mark} {leaf : ℕ} {R₀ : Finset ℕ}
local notation "prevs" => NavigationRepairFocus.prior
local notation "nexts" => NavigationRepairFocus.following


theorem Site.ends {d' x' y' i' j' a' b'}
    (one : Site h n d x y i j) (two : Site h n d' x' y' i' j')
    (first : h.lookup x=some (sepRow a b)) (second : h.lookup x'=some (sepRow a' b')) :
    a=a' ∧ b=b' := by
  have nav := Option.some.inj (one.nav.symm.trans two.nav)
  have xe : x=x' := Word.ptr.inj (congrFun nav 0)
  subst x'
  have same := Option.some.inj (first.symm.trans second)
  exact ⟨Word.ptr.inj (congrFun same 1),Word.ptr.inj (congrFun same 2)⟩

theorem Foot.resume
    (lay : Foot addr src s.heap (Page.close fs (.tip old)).ret p A)
    (plan : Plan addr slot fb tag s.heap p.node p.low p.high fs.reverse marks leaf C)
    (back : Back s.heap tail marks ptr R₀)
    (separate : Disjoint R₀ A) (outside_ : Disjoint base.keys A)
    (other : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Pin addr slot fb tag base z v arg)
    (source : Kept base s.heap) (fresh : Bounds addr slot fb tag base e)
    (same : addr old.data=addr e.data)
    (page : s.reg 28=.ptr (addr e.data)) (node : s.reg 27=.ptr leaf)
    (cursor : s.reg 21=ptr) (nil_ : s.reg 22=.nil)
    (upper : Resume addr slot fb tag base s.heap (Page.close fs (.tip e)).ret p.node A tail Q) :
    ∃t duration peak,close.Runs s t duration peak ∧ Q t := by
  induction fs using List.reverseRecOn generalizing p A C marks tail R₀ with
  | nil =>
    cases lay with
    | tip rd _ =>
      cases plan
      cases back
      rw [same] at rd
      exact upper.seed_runs source fresh rd page node cursor nil_
  | append_singleton fs f ih =>
    rw [last_frame] at lay upper
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at plan
    rw [(context_last fs f).1,(context_last fs f).2] at other
    have near : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Pin addr slot fb tag base z v arg := by
      intro z hz
      apply other
      simp only [List.mem_append] at hz ⊢
      tauto
    cases f with
    | left r =>
      have far : ∀z∈nodes r,∀v arg,src z v arg → Pin addr slot fb tag base z v arg := by
        intro z hz
        apply other
        simp [NavigationRepairFocus.following,hz]
      obtain ⟨L,R,A,B,n,d,x,y,rfl,rfl,left,right,site,cut,off,ab⟩ := Foot.split lay
      cases plan with
      | left site_ cut_ _ down =>
        cases back with
        | @cons _ _ _ _ i _ here _ rest =>
          have live := (site_.mono trim).children site
          have ends := (site_.mono trim).ends site (trim _ _ cut_) cut
          obtain rfl := live.1
          obtain rfl := ends.1
          have new_ := right.move (k:=s.heap) (fun _ _ => rfl) far
          have ext := (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp outside_).2).1
          obtain ⟨absent,dis⟩ := Finset.disjoint_insert_left.mp separate
          have next := (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp dis).2).1
          have absent' : i∉A := fun hi => absent (Finset.mem_union_right _ (Finset.mem_union_left _ hi))
          exact ih left (down.mono prior) rest next ext near (upper.left off ab source ext new_ site cut here absent')
    | right l =>
      have far : ∀z∈nodes l,∀v arg,src z v arg → Pin addr slot fb tag base z v arg := by
        intro z hz
        apply other
        simp [NavigationRepairFocus.prior,hz]
      obtain ⟨L,R,A,B,n,d,x,y,rfl,rfl,left,right,site,cut,off,ab⟩ := Foot.split lay
      cases plan with
      | right site_ cut_ _ down =>
        cases back with
        | @cons _ _ _ _ i _ here _ rest =>
          have live := (site_.mono trim).children site
          have ends := (site_.mono trim).ends site (trim _ _ cut_) cut
          obtain rfl := live.2
          obtain rfl := ends.2
          have new_ := left.move (k:=s.heap) (fun _ _ => rfl) far
          have ext := (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp outside_).2).2
          obtain ⟨absent,dis⟩ := Finset.disjoint_insert_left.mp separate
          have next := (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp dis).2).2
          have absent' : i∉B := fun hi => absent (Finset.mem_union_right _ (Finset.mem_union_right _ hi))
          exact ih right (down.mono prior) rest next ext near (upper.right off ab source ext new_ site cut here absent')

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
