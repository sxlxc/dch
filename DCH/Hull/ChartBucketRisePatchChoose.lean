module

public import DCH.Hull.ChartBucketRisePatchPass
import Mathlib.Tactic

/-! Select the complete physical repair path from the old resident layout. Only unchanged children need to provide their old tip interfaces. -/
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


variable {fs : List (Page.Frame α)} {f : Page.Frame α} {C : Finset ℕ} {leaf : ℕ}
local notation "prevs" => NavigationRepairFocus.prior
local notation "nexts" => NavigationRepairFocus.following

theorem last_frame (fs : List (Page.Frame α)) (t : Page α) (f : Page.Frame α) :
    (Page.close (fs++[f]) t).ret=f.enclose (Page.close fs t).ret := by
  induction fs generalizing t with
  | nil => rfl
  | cons a fs ih => exact ih (a.enclose t)

theorem context_last (fs : List (Page.Frame α)) (f : Page.Frame α) :
    prevs (fs++[f])=prevs [f]++prevs fs ∧ nexts (fs++[f])=nexts fs++nexts [f] := by
  induction fs with
  | nil => simp [NavigationRepairFocus.prior,NavigationRepairFocus.following]
  | cons a fs ih =>
    cases a <;> simp [NavigationRepairFocus.prior,NavigationRepairFocus.following,ih.1,ih.2,List.append_assoc]

theorem advance_area (small : Insert.insert leaf C ⊆ A)
    (absent : leaf∉C) (off : Disjoint (branchArea n d x y) (A∪B)) :
    Insert.insert leaf (touch C d x y) ⊆ branchArea n d x y ∪ (A∪B) ∧ leaf∉touch C d x y := by
  have mem := small (Finset.mem_insert_self ..)
  constructor
  · intro i hi
    simp only [branchArea,touch,Finset.mem_insert,Finset.mem_union,Finset.notMem_empty,or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl | hc
    · tauto
    · tauto
    · tauto
    · tauto
    exact .inr (.inl (small (Finset.mem_insert_of_mem hc)))
  · have stale : leaf∉branchArea n d x y :=
      fun hit => Finset.disjoint_left.mp off hit (Finset.mem_union_left _ mem)
    simp only [branchArea,touch,Finset.mem_insert,Finset.notMem_empty,or_false] at stale ⊢
    tauto

theorem Foot.split (f : Foot addr src h (Page.link l r) p A) :
    ∃ L R S T n d x y,p=L.pair R n d y ∧ A=branchArea n d x y ∪ (S ∪ T) ∧
      Foot addr src h l L S ∧ Foot addr src h r R T ∧ Site h n d x y L.node R.node ∧
      h.lookup x=some (sepRow L.high R.low) ∧
      Disjoint (branchArea n d x y) (S ∪ T) ∧ Disjoint S T := by
  generalize eq : Page.link l r=q at f
  cases f with
  | tip => cases eq
  | fork left right site cut _ _ off ab =>
    have same := Page.fork.inj eq
    obtain ⟨_,_,_,_,rfl,rfl⟩ := same
    exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,left,right,site,cut,off,ab⟩

theorem Foot.focus (lay : Foot addr src h (Page.close fs (.tip e)).ret p A)
    (outside_ : Disjoint base.keys A)
    (other : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Supply addr slot fb tag base z v arg) :
    ∃leaf marks C,Insert.insert leaf C ⊆ A ∧ leaf∉C ∧
      (∃d arg,h.lookup leaf=some (terminal d (addr e.data) arg)) ∧
      ∀k : Rows 4,(∀i∈A,i≠leaf → k.lookup i=h.lookup i) → Kept base k →
        Plan addr slot fb tag k p.node p.low p.high fs.reverse marks leaf C := by
  induction fs using List.reverseRecOn generalizing p A with
  | nil =>
    cases lay with
    | tip rd _ =>
      exact ⟨_,[],∅,by simp,Finset.notMem_empty _,⟨_,_,rd⟩,fun _ _ _ => .done⟩
  | append_singleton fs f ih =>
    rw [last_frame] at lay
    rw [(context_last fs f).1,(context_last fs f).2] at other
    have near : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Supply addr slot fb tag base z v arg := by
      intro z hz
      apply other
      simp only [List.mem_append] at hz ⊢
      tauto
    cases f with
    | left r =>
      have far : ∀z∈nodes r,∀v arg,src z v arg → Supply addr slot fb tag base z v arg := by
        intro z hz
        apply other
        simp [NavigationRepairFocus.following,hz]
      obtain ⟨L,R,A,B,n,d,x,y,rfl,rfl,left,right,site,cut,off,ab⟩ := Foot.split lay
      ·
        have ext := Finset.disjoint_union_right.mp outside_
        obtain ⟨leaf,marks,C,small,absent,rd,child⟩ := ih left (Finset.disjoint_union_right.mp ext.2).1 near
        obtain ⟨sub,no⟩ := advance_area small absent off
        refine ⟨leaf,⟨true,n,R.high⟩::marks,_,sub,no,rd,?_⟩
        intro k same kept
        obtain ⟨site_,cut_,sibling,part,more⟩ := pass small ab off outside_ same kept site cut right far
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
        exact .left site_ cut_ sibling (child _ part more)
    | right l =>
      have far : ∀z∈nodes l,∀v arg,src z v arg → Supply addr slot fb tag base z v arg := by
        intro z hz
        apply other
        simp [NavigationRepairFocus.prior,hz]
      obtain ⟨L,R,A,B,n,d,x,y,rfl,rfl,left,right,site,cut,off,ab⟩ := Foot.split lay
      ·
        rw [Finset.union_comm A B] at outside_ off ⊢
        have ext := Finset.disjoint_union_right.mp outside_
        obtain ⟨leaf,marks,C,small,absent,rd,child⟩ := ih right (Finset.disjoint_union_right.mp ext.2).1 near
        obtain ⟨sub,no⟩ := advance_area small absent off
        refine ⟨leaf,⟨false,n,L.low⟩::marks,_,sub,no,rd,?_⟩
        intro k same kept
        obtain ⟨site_,cut_,sibling,part,more⟩ := pass small ab.symm off outside_ same kept site cut left far
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
        exact .right site_ cut_ sibling (child _ part more)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
